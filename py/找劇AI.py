#!/usr/bin/python
# -*- coding: utf-8 -*-
#
# 站点: 找剧AI / 搜剧AI  https://zhaoju1.com/
# 路线: 通用 SPA + 签名 REST API（HMAC-SHA256 请求签名，需匿名会话 Cookie）
# 日期: 2026-11-24
# 依赖: 标准库 + requests；无 lxml/bs4
# 接口: homeContent / homeVideoContent / categoryContent / detailContent / searchContent / playerContent / localProxy
# vod_id 协议: 站点的 catalog 卡片 id（形如 av_xxx，长度约 90）
# 播放 id 协议: "第N集$<episode_token>"；playerContent 用 token 调 /v1/playback/resolve 换直链
#
# 站点事实（实测 2026-11-24）：
#   1. 前端 React+Vite，首页只有 2.2KB 容器，数据全走同源 /v1（nginx 反代，Cloudflare 前置）。
#   2. 每个 /v1 请求必须带三个签名头：x-ai-movie-timestamp / x-ai-movie-nonce / x-ai-movie-signature，
#      算法（从 movie-card-runtime chunk 里还原，JS 用 crypto.subtle.HMAC）：
#          msg = METHOD + "\n" + pathname + search + "\n" + timestamp(ms) + "\n" + nonce(32 hex)
#          signature = hex(HMAC-SHA256(key=站点密钥, msg))
#      另需 x-ai-movie-client-name/version/build-version/protocol-version 四个客户端标识（不参与签名）。
#   3. 会话：POST /v1/users/anonymous {"anonymous_id": "..."} → 201 + Set-Cookie ai_movie_session，
#      Cookie Path=/v1；之后所有接口靠这个 Cookie 认身份（不是 Bearer）。
#   4. 列表 /v1/browse/catalog 支持 kind 过滤 + page 真分页（page=1/2 零重叠），
#      信封 pagination={page,limit,offset,total,returned_count,has_more,next_page}，total 统一封顶 1000 → 50 页/类。
#   5. 搜索也是同一接口换参数：?q=关键词&page=N，实测「爱情」total=88、p1/p2 零重叠（真分页）；
#      传 keyword/title 无效（会退化成最新列表），只有 q 生效。q 可与 kind 组合（q+kind=movie → 120 条）。
#   6. 详情 /v1/catalog/{id} 一次返回全部集（实测《海贼王》1180 集一次给齐），每集带 token；
#      详情的 episodes[].urls 恒为空对象，真链必须靠播放接口现取。
#   7. 播放 /v1/playback/resolve/{episode_token}?view=compact 返回 24~28 条 line_options：
#      绝大多数 url_kind=m3u8/direct 是第三方采集源直链（新浪/红牛/西瓜/极速/魔都…），实测 200 + #EXTM3U → parse:0；
#      少数 url_kind=resolve_ticket（官方R、腾讯视频）要二次 POST /v1/playback/resolve-line，匿名下 401 需登录 → 直接跳过。
#   8. 配额：/v1/users/me/quota 显示 guest 每日 limit_tokens=900000，实测多次 resolve 后 used_tokens 仍为 0；
#      但 resolve-line 那条路要登录，所以源里一律不碰。
#   9. 域名 —— 本站最值钱的资产：一整套编号镜像域，两套签名密钥，全部同库（首屏片单逐条一致）。
#        找剧系（密钥 A）：zhaoju1.com / zhaoju2.com / zhaoju.ai / zhaoju3.com / zhaoju4.com / zhaoju5.com
#        搜剧系（密钥 B）：souju.ai / souju1.com / souju2.com / souju4.com / souju6.com / souju7.com
#                          / souju10.ai / souju11.com / souju17.com
#      两系前端不同（2.2KB vs 4KB）、密钥不同，但 /v1/browse/catalog 首屏片单逐条一致 → 同一后端。
#      zhaoju1.com 的 robots.txt 直接把 Sitemap 指到 https://souju.ai/sitemap.xml；
#      所有镜像页的 <link rel="canonical" href="https://souju.ai/"> 也都指向 souju.ai ——
#      即运营方公开声明的「永久域名 souju.ai」，这是本站唯一的官方锚点（没有独立发布页/公告页）。
#      镜像命名是编号序列（soujuN.com / soujuN.ai / zhaojuN.com），内置池全挂时还能按模板穷举（见 _scan）。
#
import json
import re
import time
import uuid
import hmac
import hashlib
import secrets
from urllib.parse import urlencode, quote

import requests
from base.spider import Spider

UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
      '(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36')

API = '/v1'
PLIMIT = 20         # browse 实测 limit 默认 20，显式传同值才能让 total/pagination 与壳端翻页对齐
PAGE_CAP = 50       # total 被站点封顶 1000，1000/20=50 页；page=50 时 has_more=false（实测）
SEG = 1900          # 单条 vod_play_url ≤2048B 截断，超长剧按集切段
TTL = 180           # 列表缓存 3 分钟
DET_TTL = 900       # 详情缓存 15 分钟（含全部集 token，缓存能省掉 1180 集那种大响应）
PLAY_TTL = 300      # 播放解析缓存 5 分钟
COOL = 30           # 域级失败冷却
GAP = 0.7           # 单域礼貌间隔（签名接口对频率敏感）
DOM_TTL = 21600     # 域锁定 6h
LAST = [0.0]

# CF 前置站可能无视 Accept-Encoding 直接回 zstd 压缩体（requests 只自动解 gzip/deflate），
# 命中这个魔数就手动 decompress，否则拿到的是一堆乱码二进制。
ZSTD_MAGIC = b'\x28\xb5\x2f\xfd'

# 两把签名密钥：同一后端，两套前端品牌各用一把。域前缀决定用哪把（zhaoju→SEC_ZJ，souju→SEC_SJ）
# 密钥随前端构建滚动（写死在 movie-card-runtime chunk 里），401 时源会回抓该域 JS 自愈（见 _heal）
SEC_ZJ = '8f18c8e472a9fefbab7108f5c447f69b48a4b5d34f662ed83163167fc10fb3b8'
SEC_SJ = 'f39d73aa7a6426203cdee1ef17b31d3b7ea8c23f4c59c62a3a8aa0f39ee5e79d'

# 域池：host + 该域自己的签名密钥。按优先级排（前端先进 zhaoju 系，主域挂了才下滑）
# 全部实测 200 且同库（同一首屏片单），souju5.com、zhaoju0.com 实测不通故不列
DOMS = [
    ('https://zhaoju1.com', SEC_ZJ),
    ('https://zhaoju2.com', SEC_ZJ),
    ('https://zhaoju.ai', SEC_ZJ),
    ('https://zhaoju3.com', SEC_ZJ),
    ('https://zhaoju4.com', SEC_ZJ),
    ('https://zhaoju5.com', SEC_ZJ),
    ('https://souju.ai', SEC_SJ),
    ('https://souju1.com', SEC_SJ),
    ('https://souju2.com', SEC_SJ),
    ('https://souju4.com', SEC_SJ),
    ('https://souju6.com', SEC_SJ),
    ('https://souju7.com', SEC_SJ),
    ('https://souju10.ai', SEC_SJ),
    ('https://souju11.com', SEC_SJ),
    ('https://souju17.com', SEC_SJ),
]

# 客户端标识：不参与签名，但缺了会被当成未知客户端（实测不带也能过，带上更稳）
CLIENT = {
    'x-ai-movie-client-name': 'movie-search-frontend',
    'x-ai-movie-client-version': '1.0.0',
    'x-ai-movie-build-version': 'zhaoju-ai-v2026.11.22.1-default-directory-45542fa343be-web',
    'x-ai-movie-protocol-version': '2026-07-05.library-v2.playback-v1',
}

# 站点真实一级栏目 = API 的 content_kind 枚举（前端 zod 里 os 映射中文字段），adult 实测 0 卡片故不列
CLASSES = [
    {'type_id': 'all', 'type_name': '全部'},
    {'type_id': 'movie', 'type_name': '电影'},
    {'type_id': 'series', 'type_name': '电视剧'},
    {'type_id': 'short_drama', 'type_name': '短剧'},
    {'type_id': 'anime', 'type_name': '动漫'},
    {'type_id': 'variety', 'type_name': '综艺'},
    {'type_id': 'documentary', 'type_name': '纪录片'},
    {'type_id': 'sports', 'type_name': '体育'},
]


def _gap():
    """单域礼貌间隔。不加会怎样：签名接口 + 1180 集大响应叠在一起会被 CF 前置限频。"""
    d = GAP - (time.time() - LAST[0])
    if d > 0:
        time.sleep(d)
    LAST[0] = time.time()


def _s(v, n=0):
    """字段清洗：压空白、去标签。"""
    t = '' if v is None else str(v)
    t = re.sub(r'<[^>]+>', ' ', t)
    t = re.sub(r'\s+', ' ', t).strip()
    return t[:n] if n else t


def _bust(path):
    """破缓存：GET 追加毫秒戳 ?cb=；签名串含 search，所以会跟着自动重算。"""
    return path + ('&' if '?' in path else '?cb=') + str(int(time.time() * 1000))


def _decode(r):
    """响应体解码：命中 zstd 魔数就手动 decompress（壳端不一定装 zstandard，失败回空），否则取 text。"""
    body = r.content or b''
    if body[:4] == ZSTD_MAGIC:
        try:
            import zstandard
            return zstandard.ZstdDecompressor().decompress(body).decode('utf-8', 'ignore')
        except Exception:
            return ''
    return r.text


def _join(v, n=3):
    """数组字段取前 n 项拼串（演员/导演用）。"""
    if isinstance(v, list):
        return '/'.join([_s(x) for x in v[:n] if _s(x)])
    return _s(v)


class Spider(Spider):
    # ---------- 运行时状态（类属性：壳端二次 init 不清 token/缓存/域锁定） ----------
    _host_v = None
    _host_t = 0.0
    _secret_v = ''
    _cool = {}
    _cache = {}
    _sess = set()

    # 绑定配置：二次 init 只覆盖实例属性，禁止重置类属性
    def init(self, extend=''):
        """绑定 extend（可手填 domains/secrets/img）与 session；缓存与域锁定放类属性，二次 init 不清。"""
        self.extend = extend if isinstance(extend, str) else ''
        self.img = ''
        self.extra = []
        self.sec_override = {}
        try:
            j = json.loads(self.extend) if self.extend else {}
            if isinstance(j, dict):
                if j.get('img'):
                    self.img = str(j['img'])
                v = j.get('domains') or j.get('domain') or j.get('host')
                if isinstance(v, str):
                    self.extra = [x.strip() for x in v.split(',') if x.strip()]
                elif isinstance(v, list):
                    self.extra = [str(x).strip() for x in v if str(x).strip()]
                if isinstance(j.get('secrets'), dict):
                    self.sec_override = j['secrets']
                if j.get('secret'):
                    self.sec_override['*'] = str(j['secret'])
        except Exception:
            pass
        self.s = requests.Session()
        self.s.headers.update({
            'User-Agent': UA,
            'Accept': 'application/json',
            'Accept-Language': 'zh-CN,zh;q=0.9',
        })
        # 代理：读环境变量；出网被挡时至少不整源不可用
        self.s.proxies=requests.utils.getproxies()

    # 壳端显示名
    def getName(self):
        """壳端源列表里的名字。"""
        return '找剧AI'

    # ---------- 域池 / 签名 ----------
    # 取候选域：内置池 + extend 手填（手填可覆盖同域密钥）
    def _cands(self):
        """候选 (host, secret) 列表；extend 里同域会覆盖密钥，新域按 * 通配密钥兜底。"""
        out = []
        for h, sec in DOMS:
            h = h.rstrip('/')
            out.append((h, self.sec_override.get(h) or self.sec_override.get('*') or sec))
        for h in self.extra:
            h = h if h.startswith('http') else 'https://' + h
            h = h.rstrip('/')
            out.append((h, self.sec_override.get(h) or self.sec_override.get('*')
                        or (SEC_ZJ if 'zhaoju' in h else SEC_SJ)))
        return out

    # 组装 query 串：必须与签名用的串逐字符一致，所以自己编码，不让 requests 再动
    def _url(self, path, params=None):
        """拼 path?query（quote_plus 与浏览器 URLSearchParams 一致：空格变 +）。"""
        if not params:
            return path
        q = urlencode([(k, v) for k, v in params.items() if v is not None and v != ''], quote_via=quote)
        return path + ('&' if '?' in path else '?') + q

    # 三个签名头：method\npath?query\nts\nnonce → HMAC-SHA256 hex
    def _sig(self, secret, path_q, method='GET'):
        """按 JS 原样签名：注意换行分隔与 path 含 search，错一个字符就是 401。"""
        ts = str(int(time.time() * 1000))
        nonce = secrets.token_hex(16)
        msg = '%s\n%s\n%s\n%s' % (method.upper(), path_q, ts, nonce)
        return {
            'x-ai-movie-timestamp': ts,
            'x-ai-movie-nonce': nonce,
            'x-ai-movie-signature': hmac.new(secret.encode(), msg.encode(), hashlib.sha256).hexdigest(),
        }

    # 组装完整请求头
    def _hdr(self, secret, path_q, method='GET'):
        """基础头 + 客户端标识 + 签名头。"""
        h = {'User-Agent': UA, 'Accept': 'application/json',
             'Accept-Language': 'zh-CN,zh;q=0.9'}
        h.update(CLIENT)
        h.update(self._sig(secret, path_q, method))
        return h

    # 握手：POST /v1/users/anonymous 拿 ai_movie_session Cookie
    def _handshake(self, host, secret):
        """匿名会话：成功即把该域记进 _sess，后续请求复用 Cookie（Cookie Path=/v1，按域隔离）。"""
        aid = '%s:%s' % (format(int(time.time() * 1000), 'x'), str(uuid.uuid4()))
        p = API + '/users/anonymous'
        try:
            _gap()
            r = self.s.post(host + p, json={'anonymous_id': aid},
                            headers=self._hdr(secret, p, 'POST'), timeout=20)
            if r.status_code in (200, 201):
                Spider._sess.add(host)
                return True
            return False
        except Exception:
            return False

    # 密钥自愈：从该域前端 chunk 里重新抠 64 位 hex，逐个试握手
    def _heal(self, host):
        """前端换构建时会换密钥：回抓 movie-card-runtime chunk 提 hex，试通即写入类属性。"""
        try:
            idx = self.s.get(host + '/', timeout=15, headers={'User-Agent': UA}).text
            mc = (re.findall(r'(/assets/movie-card-runtime-[^"\']+\.js)', idx) or [None])[0]
            if not mc:
                mn = (re.findall(r'src="(/assets/main-[^"\']+\.js)"', idx) or [None])[0]
                if not mn:
                    return ''
                body = self.s.get(host + mn, timeout=20, headers={'User-Agent': UA}).text
                mc = (re.findall(r'(/assets/movie-card-runtime-[^"\']+\.js)', body) or [None])[0]
            if not mc:
                return ''
            js = _decode(self.s.get(host + mc, timeout=20, headers={'User-Agent': UA})) or ''
            # 用 finditer 收集候选（也兼容页面里同一密钥重复出现在多处的情况）
            cands = []
            for m in re.finditer(r'"([0-9a-f]{64})"', js):
                c = m.group(1)
                if c not in cands:
                    cands.append(c)
            for cand in cands[:4]:
                p = API + '/users/anonymous'
                aid = '%s:%s' % (format(int(time.time() * 1000), 'x'), str(uuid.uuid4()))
                r = self.s.post(host + p, json={'anonymous_id': aid},
                                headers=self._hdr(cand, p, 'POST'), timeout=20)
                if r.status_code in (200, 201):
                    Spider._secret_v = cand
                    return cand
        except Exception:
            pass
        return ''

    # 域解析：锁定优先，逐个握手探活，失败写冷却
    def _host(self):
        """返回 (host, secret)；锁定域优先，探活失败写 30s 冷却换下一个。"""
        now = time.time()
        if Spider._host_v and now - Spider._host_t < DOM_TTL:
            return Spider._host_v, Spider._secret_v
        # 墙钟预算 20s：6 个域逐个握手，全挂也不能把首屏拖死
        deadline = time.time() + 20
        for h, sec in self._cands():
            if time.time() > deadline:
                break
            if h in Spider._cool and now - Spider._cool[h] < COOL:
                continue
            if h not in Spider._sess:
                if not self._handshake(h, sec):
                    Spider._cool[h] = now
                    continue
            Spider._host_v, Spider._host_t, Spider._secret_v = h, now, sec
            return h, sec
        # 内置池全灭才走镜像穷举（正常情况下 20s 内早锁上了，这里极少触发）
        hit = self._scan()
        if hit:
            return hit
        h, sec = DOMS[0][0], self.sec_override.get('*') or DOMS[0][1]
        return h, sec

    # 镜像穷举：运营方用编号序列批量注册镜像域（已实测 souju3/4/6/7/11/17.com、souju10.ai、
    # zhaoju3/4/5.com/zhaoju1.ai 全部同库），所以内置池全挂时可按模板猜下一批
    def _scan(self):
        """按 soujuN.com / soujuN.ai / zhaojuN.com 模板穷举镜像域，第一个握手成功即锁定。"""
        tmpl = []
        for i in range(1, 13):
            tmpl.append('https://souju%d.com' % i)
            tmpl.append('https://souju%d.ai' % i)
        for i in range(1, 8):
            tmpl.append('https://zhaoju%d.com' % i)
        # 墙钟预算 18s：穷举是兜底，宁可少探几个也不能把首屏拖到超时
        deadline = time.time() + 18
        now = time.time()
        seen = set(c[0] for c in self._cands())    # 内置池里试过的域不再重复
        for h in tmpl:
            if time.time() > deadline:
                break
            if h in seen:
                continue
            if h in Spider._cool and now - Spider._cool[h] < COOL:
                continue
            sec = SEC_ZJ if 'zhaoju' in h else SEC_SJ
            if self._handshake(h, sec):
                Spider._host_v, Spider._host_t, Spider._secret_v = h, now, sec
                return h, sec
            Spider._cool[h] = now
        return None

    # 判死：写冷却 + 清锁定
    def _drop(self, host):
        """当前域失败：冷却 30s 并解锁，下次请求自动试下一个域。"""
        Spider._cool[host] = time.time()
        Spider._sess.discard(host)
        if Spider._host_v == host:
            Spider._host_v, Spider._host_t = None, 0.0

    # 统一调 API：签名 + Cookie，401 时补握手或自愈密钥
    def _api(self, path, params=None, ttl=TTL, method='GET', body=None):
        """GET/POST /v1/*。缓存键不含 host，换域后同参仍命中。"""
        p = self._url(path, params)
        if not ttl:
            p = _bust(p)      # 强制刷新时加毫秒戳，绕开 CF 缓存变体
        ck = '%s|%s' % (method.upper(), p)
        now = time.time()
        if ttl and ck in Spider._cache and now - Spider._cache[ck][0] < ttl:
            return Spider._cache[ck][1]
        for attempt in (0, 1, 2):
            host, sec = self._host()
            if not sec:
                return {}
            if host not in Spider._sess and not self._handshake(host, sec):
                self._drop(host)
                continue
            try:
                _gap()
                hd = self._hdr(sec, p, method)
                if method.upper() == 'GET':
                    r = self.s.get(host + p, headers=hd, timeout=25)
                else:
                    r = self.s.post(host + p, json=body, headers=hd, timeout=25)
                if r.status_code == 401:
                    # 会话过期 → 重握手；签名失效 → 回抓前端取新密钥
                    txt = r.text or ''
                    if 'signature' in txt:
                        new = self._heal(host)
                        if new:
                            Spider._secret_v = new
                            Spider._host_t = time.time()
                        else:
                            self._drop(host)
                    else:
                        Spider._sess.discard(host)
                    continue
                if r.status_code == 429:
                    # 签名站对频率敏感：429 是限流不是坏域，退避后同域重试，绝不换域/写冷却
                    time.sleep(1.2 + attempt * 0.6)
                    continue
                if r.status_code >= 400:
                    return {}
                j = json.loads(_decode(r) or '{}')
                if ttl:
                    Spider._cache[ck] = (now, j)
                return j
            except Exception:
                self._drop(host)
        return {}

    # ---------- 字段映射 ----------
    # 封面域可换：海报走百度图床代理，被封时用 extend.img 整体改域
    def _pic(self, u):
        """封面替换：extend.img 给了就换 host（path/query 不动），否则原样。"""
        v = _s(u)
        if not v or not self.img:
            return v
        m = re.match(r'(?:https?:)?//[^/]+(/.*)$', v)
        return (self.img.rstrip('/') + m.group(1)) if m else v

    # API 卡片 → 壳端列表项
    def _item(self, c):
        """列表项：卡片已带 year/area/genres/remarks，短剧和综艺会缺 episode_count，不进 remarks。"""
        return {
            'vod_id': _s(c.get('id')),
            'vod_name': _s(c.get('title')),
            'vod_pic': self._pic(c.get('poster_url') or c.get('carousel_url')),
            'vod_remarks': _s(c.get('remarks') or c.get('update_status')),
            'vod_year': _s(c.get('year')),
            'vod_area': _s(c.get('area')),
            'vod_lang': _s(c.get('language')),
            'type_name': _s(((c.get('genres') or [''])[0] if (c.get('genres') or []) else '')),
            'vod_director': _join(c.get('directors'), 2),
            'vod_actor': _join(c.get('actors'), 3),
        }

    # 批量转换，剔空 id
    def _items(self, lst):
        """剔掉没有 id 的卡片：壳端拿到空 id 会点出白页。"""
        out = []
        for c in (lst or []):
            if isinstance(c, dict) and c.get('id'):
                out.append(self._item(c))
        return out

    # 分页页码：total 封顶 1000，按 limit 折算并夹到实测上限
    def _pages(self, pg):
        """pagecount 只取站点信封 total；total=1000 时 50 页，实测 page50 has_more=false。"""
        try:
            j = pg or {}
            total = int(j.get('total') or 0)
        except Exception:
            total = 0
        if total <= 0:
            return 1
        n = (total + PLIMIT - 1) // PLIMIT
        return max(1, min(n, PAGE_CAP))

    # 单线按 1900B 切段
    def _split(self, items, name):
        """按 # 累加 UTF-8 字节切段，超 SEG 开新段并加 (1)(2)，froms 与 urls 等长。"""
        eps = [x for x in items if x]
        if not eps:
            return [], []
        segs, buf, cur = [], [], 0
        for e in eps:
            b = len(e.encode('utf-8')) + (1 if buf else 0)
            if buf and cur + b > SEG:
                segs.append('#'.join(buf))
                buf, cur = [], 0
                b = len(e.encode('utf-8'))
            buf.append(e)
            cur += b
        if buf:
            segs.append('#'.join(buf))
        names = [name] if len(segs) == 1 else ['%s(%d)' % (name, i + 1) for i in range(len(segs))]
        return segs, names

    # ---------- 六接口 ----------
    # 首页栏目：本地 CLASSES（= API 的 content_kind 枚举）
    def homeContent(self, filter=False):
        """首页：class 用本地 CLASSES，列表复用 /v1/feed/home 的 sections。"""
        return {'class': CLASSES, 'list': self._home_items()}

    # 首页视频：与 homeContent 共用同一份缓存，零额外请求
    def homeVideoContent(self):
        """壳端另调一次首页视频：复用 feed 缓存。"""
        return {'list': self._home_items()}

    # 首页取数：8 个 section 各取前 8 部去重（全量 96 部会让首屏太平）
    def _home_items(self):
        """feed 的 sections 是真实栏目（大家都在看/韩剧在追/日剧上新/美剧续看/国产新剧/高分电影/电影热播/院线热映）。"""
        d = self._api(API + '/feed/home', None, TTL)
        raw, seen = [], set()
        for sec in (d.get('sections') or []):
            n = 0
            for c in (sec.get('cards') or []):
                cid = c.get('id')
                if not cid or cid in seen:
                    continue
                seen.add(cid)
                raw.append(c)
                n += 1
                if n >= 8:
                    break
        return self._items(raw)

    # 分类：browse?kind=&page=，pagecount 取信封 total 折算
    def categoryContent(self, tid, pg, filter=False, extend=None):
        """分类：all 不带 kind；其余按 content_kind 过滤，均实测 20/页真翻页。"""
        tid = str(tid or 'all')
        pg = int(str(pg or '1').strip() or 1)
        p = {'page': pg, 'limit': PLIMIT}
        if tid and tid not in ('all', '0', ''):
            p['kind'] = tid
        d = self._api(API + '/browse/catalog', p)
        return {
            'list': self._items(d.get('cards') or []),
            'page': pg,
            'pagecount': self._pages(d.get('pagination') or {}),
            'limit': PLIMIT,
            'total': int((d.get('pagination') or {}).get('total') or 0),
        }

    # 详情：catalog/{id} 一次给全部分集（海贼王 1180 集一次齐）
    def detailContent(self, ids):
        """详情：单接口拿全元数据 + 集 token，不逐集请求；无直链字段所以播放时才 resolve。

        注意壳端有时传裸串而不是 list：对 str 先包一层，否则 ids[0] 会取到首字符。
        """
        if isinstance(ids, str):
            ids = [ids]
        vid = _s((ids or [''])[0]).split('|')[-1].strip()
        if not vid:
            return {'list': []}
        d = self._api(API + '/catalog/' + quote(vid), None, DET_TTL)
        if not d:
            return {'list': []}
        eps = d.get('episodes') or []
        sid = 1                    # 本站只有一条在线线路（sid 固定 1），超长剧按集切段而不是拆线
        parts = []
        for e in eps:
            if not isinstance(e, dict):
                continue
            tok = e['token'] if 'token' in e else ''
            if not tok:
                continue
            no = e['number'] if 'number' in e else (len(parts) + 1)
            nm = _s(e['title']) or ('第%s集' % no)
            parts.append('%s$%s' % (nm, tok))
        if not parts:
            return {'list': []}
        segs, names = self._split(parts, '正片')
        return {'list': [{
            'vod_id': vid,
            'vod_name': _s(d.get('title')),
            'vod_pic': self._pic(d.get('poster_url')),
            'vod_remarks': _s(d.get('remarks') or d.get('episode_progress_text')),
            'vod_year': _s(d.get('year')),
            'vod_area': _s(d.get('area')),
            'vod_lang': _s(d.get('language')),
            'type_name': _s(((d.get('genres') or [''])[0] if (d.get('genres') or []) else '')),
            'vod_director': _join(d.get('directors'), 2),
            'vod_actor': _join(d.get('actors'), 5),
            'vod_content': _s(d.get('description'), 900),
            'vod_play_from': '$$$'.join(names),
            'vod_play_url': '$$$'.join(segs),
        }]}

    # 搜索：browse?q=&page=，实测真分页（爱情 total=88，p1/p2 零重叠）
    def searchContent(self, key, quick=False, pg='1'):
        """搜索参数是 q（传 keyword/title 会被忽略并退化成最新列表）。"""
        q = _s(key)
        pg = int(str(pg or '1').strip() or 1)
        if not q:
            return {'list': [], 'page': pg, 'pagecount': 1, 'limit': PLIMIT, 'total': 0}
        d = self._api(API + '/browse/catalog', {'q': q, 'page': pg, 'limit': PLIMIT})
        return {
            'list': self._items(d.get('cards') or []),
            'page': pg,
            'pagecount': self._pages(d.get('pagination') or {}),
            'limit': PLIMIT,
            'total': int((d.get('pagination') or {}).get('total') or 0),
        }

    # 播放：episode_token → /v1/playback/resolve/{token} → line_options 里第一条采集直链
    def playerContent(self, flag, id, vipFlags=None):
        """播放：本站直出第三方采集 m3u8（实测 200 + #EXTM3U → parse:0）。

        line_options 里有两类：url_kind=m3u8/direct 可直接播；url_kind=resolve_ticket
        （官方R、腾讯视频等）要 POST /v1/playback/resolve-line，匿名下固定 401 login_required，
        所以这里只认 http 直链，一条都不剩才降级 parse:1。
        """
        raw = _s(id)
        tok = raw.split('$')[-1].strip()
        if not tok.startswith('av_'):
            return {'parse': 1, 'url': raw, 'header': {'User-Agent': UA}}
        p = API + '/playback/resolve/' + quote(tok)
        d = self._api(p, {'view': 'compact'}, PLAY_TTL)
        if not d:
            # 401/404 多半是该集要登录（playback_user_session_required），不给空链硬播
            return {'parse': 1, 'url': '', 'header': {'User-Agent': UA}}
        url = ''
        for o in (d.get('line_options') or []):
            u = _s(o.get('url'))
            if u.startswith('http') and (o.get('url_kind') == 'm3u8' or '.m3u8' in u or o.get('resolve_mode') == 'direct'):
                url = u
                break
        if not url:
            for o in (d.get('line_options') or []):
                u = _s(o.get('url'))
                if u.startswith('http'):
                    url = u
                    break
        if not url:
            return {'parse': 1, 'url': '', 'header': {'User-Agent': UA}}
        return {'parse': 0, 'url': url, 'header': {'User-Agent': UA, 'Referer': None}}

    # 图片代理：海报走 gimg0.baidu.com 代理串，直连偶发 403/超时时由壳端走这里
    def localProxy(self, param):
        """图片代理：返回 [code, ctype, bytes]；空 body 与坏状态一律 404，不返 200 空图。"""
        try:
            u = ''
            if isinstance(param, dict):
                u = param.get('url') or param.get('u') or ''
            if not u or not u.startswith('http'):
                return [404, 'text/plain', b'']
            _gap()
            r = self.s.get(u, timeout=15, headers={'User-Agent': UA, 'Referer': None})
            if r.status_code != 200 or not (r.content or b''):
                return [404, 'text/plain', b'']
            return [200, r.headers.get('Content-Type') or 'image/jpeg', r.content]
        except Exception:
            return [404, 'text/plain', b'']
