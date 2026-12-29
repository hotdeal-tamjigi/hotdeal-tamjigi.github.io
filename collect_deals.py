#!/usr/bin/env python3
"""
핫딜탐지기 (Hotdeal Radar) — 실시간 핫딜 수집기

공개 RSS 피드 2곳에서 최신 핫딜을 가져와 정리한 뒤
  - deals.json  (기계 판독용)
  - data.js     (index.html을 file:// 로 열어도 CORS 없이 동작하도록 인라인 데이터)
를 갱신합니다.

원칙
  * 공개 RSS 1회 요청 + 선별된 딜의 상세 페이지 1회 요청(딜당 1회, 간격 두고)만 사용합니다.
  * 사이트에서 확인되지 않은 값(할인율, 역대최저가, 품절 여부)은 절대 지어내지 않습니다.
  * 수집 실패 시 기존 deals.json / data.js 를 덮어쓰지 않고 종료합니다.

사용법
  python3 collect_deals.py            # 수집 후 deals.json, data.js 갱신
  python3 collect_deals.py --dry-run  # 파일을 쓰지 않고 결과만 출력
"""

from __future__ import annotations

import argparse
import hashlib
import html as H
import json
import re
import sys
import time
import urllib.error
import urllib.request
from collections import defaultdict
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from xml.etree import ElementTree as ET

# ────────────────────────────── 설정 ──────────────────────────────
SITE_DIR = Path(__file__).resolve().parent
KST = timezone(timedelta(hours=9))

BRAND = "핫딜탐지기"
USER_AGENT = (
    "HotdealRadar/1.0 (+https://github.com/hotdeal-tamjigi/hotdeal-tamjigi.github.io; "
    "personal deal aggregator; public RSS reader)"
)
REQUEST_TIMEOUT = 25
DETAIL_TIMEOUT = 15          # 상세 페이지 요청 타임아웃(초) — 짧게
DETAIL_PAUSE_SEC = 1.2      # 상세 페이지 요청 사이 간격(초)
MAX_DETAIL_FETCH = 32       # 상세 페이지 최대 요청 수 (딜당 1회)
MAX_DEALS = 30              # 사이트에 싣는 최대 딜 수
MAX_AGE_HOURS = 24          # 이 시간 안에 올라온 딜만
MIN_DEALS_OK = 5            # 이보다 적으면 실패로 보고 기존 파일 유지

# 상세 페이지에서 얻은 원본 링크·썸네일 캐시 (같은 딜은 다시 요청하지 않음)
CACHE_PATH = SITE_DIR / "image_cache.json"
MAX_CACHE_ITEMS = 600

# 이미 @hotdeal_tamjigi Threads에 게시한 딜 목록 — 사이트/수집기에서 제외
POSTED_EXCLUDE_PATH = SITE_DIR / "posted_exclude.json"

# 🔥 미친특가 기준 (index.html의 isCrazy()와 동일하게 유지)
CRAZY_LOWEST_MAX_PRICE = 30000      # 역대최저 + 3만원 이하
CRAZY_DISCOUNT_PCT = 45             # 할인 45% 이상 + 5만원 이하
CRAZY_DISCOUNT_MAX_PRICE = 50000
CRAZY_CHEAP_MAX_PRICE = 10000       # 1만원 이하 + 자취·생필품/식품
CRAZY_CHEAP_CATS = ("자취·생필품", "식품")

FEEDS = [
    {
        "id": "hotdeals",
        "name": "핫딜알림 (hotdeals.kr) 공개 RSS",
        "url": "https://www.hotdeals.kr/feeds/deals.xml",
    },
    {
        "id": "dudeoji",
        "name": "핫딜 두더지 (dudeoji.com) 공개 RSS",
        "url": "https://dudeoji.com/rss.xml",
    },
]

CATEGORIES = ["자취·생필품", "식품", "디지털·가전", "패션·뷰티", "기타"]

# 핫딜알림 RSS의 원본 게시판 카테고리 → 사이트 카테고리
HOTDEALS_CAT_MAP = {
    "가전": "디지털·가전",
    "디지털": "디지털·가전",
    "디지털/가전": "디지털·가전",
    "PC/하드웨어": "디지털·가전",
    "PC관련": "디지털·가전",
    "게임/SW": "디지털·가전",
    "식품": "식품",
    "식품/건강": "식품",
    "음식": "식품",
    "먹거리": "식품",
    "생활/식품": "식품",
    "생활용품": "자취·생필품",
    "생활/건강": "자취·생필품",
    "출산/육아": "자취·생필품",
    "의류": "패션·뷰티",
    "의류/잡화": "패션·뷰티",
    "화장품": "패션·뷰티",
    "화장품/미용": "패션·뷰티",
    "뷰티/미용": "패션·뷰티",
    "패션잡화": "패션·뷰티",
    "패션/의류": "패션·뷰티",
    "스포츠/레저": "패션·뷰티",
    "여가/생활편의": "기타",
    "기타": "기타",
    "국내 기타": "기타",
}

# 쇼핑몰 이름 정규화 (표기 흔들림 흡수)
MALL_MAP = {
    "쿠팡": "쿠팡",
    "coupang": "쿠팡",
    "무신사": "무신사",
    "musinsa": "무신사",
    "네이버": "네이버",
    "스마트스토어": "네이버",
    "smartstore_naver": "네이버",
    "네이버쇼핑": "네이버",
    "지마켓": "G마켓",
    "g마켓": "G마켓",
    "11번가": "11번가",
    "11st": "11번가",
    "옥션": "옥션",
    "롯데온": "롯데온",
    "카카오": "카카오톡딜",
    "카카오 톡딜": "카카오톡딜",
    "카카오톡딜": "카카오톡딜",
    "톡딜": "카카오톡딜",
    "토스쇼핑": "토스쇼핑",
    "토스": "토스쇼핑",
    "알리": "알리익스프레스",
    "알리익스프레스": "알리익스프레스",
    "aliexpress": "알리익스프레스",
    "아마존": "아마존",
    "amazon": "아마존",
    "다이렉트게임즈": "다이렉트게임즈",
    "패션플러스": "패션플러스",
    "하프클럽": "하프클럽",
    "위메프": "위메프",
    "티몬": "티몬",
    "SSG": "SSG닷컴",
    "신세계": "SSG닷컴",
    "다나와": "다나와",
    "패션플러스": "패션플러스",
}

# 카테고리 판별용 키워드 (원본 카테고리가 없거나 '기타'일 때만 사용)
KEYWORD_CATEGORY = [
    ("디지털·가전", [
        "이어폰", "헤드폰", "스피커", "스팀키", "게임", "PS5", "플레이스테이션", "콘솔",
        "보조배터리", "배터리", "충전기", "충전", "케이블", "멀티탭", "어댑터", "돼지코",
        "모니터", "노트북", "컴퓨터", "조립PC", "데스크탑", "키보드", "마우스", "SSD",
        "RAM", "메모리", "DDR", "그래픽", "프로세서", "CPU", "블랙박스", "태블릿",
        "스마트워치", "워치", "드라이기", "커피머신", "음식물처리기", "가습기", "공기청정기",
        "청소기", "선풍기", "가전", "프린터", "빔프로젝터", "TV", "모니터", "헤어드라이기",
        "에어팟", "버즈", "스마트", "전자동", "무선", "충전 케이블", "C타입", "USB",
    ]),
    ("패션·뷰티", [
        "페이스워시", "클렌징", "크림", "세럼", "에센스", "로션", "스킨", "향수",
        "화장품", "립스틱", "립밤", "립글로우", "립 틴트", "쿠션", "파운데이션", "마스크팩",
        "선크림", "샴푸", "헤어토닉", "헤어트리트먼트", "티셔츠", "셔츠", "바지", "팬츠", "자켓", "재킷", "코트",
        "패딩", "점퍼", "후리스", "맨투맨", "니트", "신발", "운동화", "러닝화", "부츠",
        "가방", "백팩", "모자", "양말", "속옷", "브래지어", "지갑", "벨트", "주얼리",
        "귀걸이", "목걸이",
    ]),
    ("자취·생필품", [
        "키친타월", "화장지", "휴지", "물티슈", "세제", "섬유유연제", "치약", "칫솔",
        "수세미", "주방", "랩", "비닐봉지", "종량제", "핫팩", "전기요", "이불", "베개",
        "수건", "우산", "건전지", "후크", "정리함", "바구니", "걸레", "청소", "방향제",
        "제습제", "제습", "곰팡이", "해충", "옷걸이", "선반", "매트", "커튼", "빨래",
        "세탁", "식기", "텀블러", "도마", "냄비", "프라이팬", "행거", "수납",
        "화분", "손소독", "마스크", "면봉", "전등", "소켓", "문풍지", "단열",
        "지퍼백", "행주", "종이컵", "호일", "키친", "빨대",
    ]),
    ("식품", [
        "삼겹살", "소시지", "치킨", "피자", "김치", "쌀", "경기미", "생수", "음료", "커피",
        "과자", "라면", "떡", "빵", "계란", "유정란", "우유", "치즈", "고춧가루",
        "참기름", "닭가슴살", "닭날개", "과일", "채소", "육회", "육사시미", "국밥",
        "곰탕", "아이스티", "식혜", "호올스", "꼬깔콘", "신짱", "아르기닌", "비타민",
        "영양제", "홍삼", "견과", "병아리콩", "두부", "어묵", "만두", "베이컨", "고등어",
        "연어", "새우", "소고기", "돼지고기", "닭고기", "과메기", "젓갈", "장아찌",
        "다시다", "소스", "기름", "설탕", "소금", "간장", "된장", "고추장", "미역",
        "멸치", "떡볶이", "핫도그", "렐리쉬", "쿠키", "초콜릿", "젤리", "사탕",
        "탄산", "주스", "녹차", "홍차", "보리차", "두유", "요거트", "떠먹는",
        "생막창", "삼겹", "목살", "갈비", "돈까스", "튀김", "누룽지", "시리얼",
        "푸룬", "찌개", "삼계탕", "순대국", "냉동", "아르기닌",
        "첵스초코", "켈로그", "콘푸레이크", "오레오", "아이스크림", "빙과",
        "닭볶음", "절단육", "닭정육", "훈제", "생수", "탄산수",
    ]),
]

# 다른 카테고리 키워드와 겹쳐 오판되기 쉬운 단어는 먼저 처리한다.
PRE_CHECK_CATEGORY = [
    ("식품", ("아이스크림", "빙과")),
]

SOLD_OUT_KW = ("품절", "일시품절", "재고없음")
ENDED_KW = ("판매종료", "판매 종료", "행사종료", "행사 종료", "이벤트 종료", "종료", "마감")


# ────────────────────────────── 유틸 ──────────────────────────────
def fetch_text(url: str, timeout: float | None = None) -> str:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "application/rss+xml, application/xml, application/xhtml+xml, "
                      "text/html, text/plain;q=0.8, */*;q=0.5",
            "Accept-Language": "ko-KR,ko;q=0.9",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout or REQUEST_TIMEOUT) as resp:
        raw = resp.read()
        charset = resp.headers.get_content_charset() or "utf-8"
    return raw.decode(charset, errors="replace")


def now_kst() -> datetime:
    return datetime.now(KST)


def to_iso_kst(dt: datetime) -> str:
    return dt.astimezone(KST).isoformat(timespec="seconds")


def parse_rfc822_kst(s: str) -> datetime | None:
    try:
        dt = parsedate_to_datetime(s.strip())
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(KST)
    except Exception:
        return None


def clean_text(s: str) -> str:
    s = H.unescape(s or "")
    s = re.sub(r"<[^>]+>", " ", s)
    s = re.sub(r"\s+", " ", s)
    return s.strip()


def parse_int(s: str) -> int | None:
    if not s:
        return None
    digits = re.sub(r"[^\d]", "", s)
    return int(digits) if digits else None


# ────────────────────────────── 제목 파싱 ──────────────────────────────
def split_discount(title: str) -> tuple[str, int | None]:
    """제목에 원문이 명시한 할인율만 추출 (없으면 None)."""
    pct = None
    t = title.strip()

    # "17% ▼ ..." / "17% 할인! ..." / "17%↓ ..."
    m = re.match(r"^\s*(\d{1,3})\s*%\s*(?:▼|⬇|↓|할인\s*!?)\s*", t)
    if m:
        pct = int(m.group(1))
        t = t[m.end():].strip()
    # "[최대26%할인] ..." / "[최대 26% 할인]"
    if pct is None:
        m = re.match(r"^\s*\[?\s*최대\s*(\d{1,3})\s*%\s*할인\s*\]?\s*", t)
        if m:
            pct = int(m.group(1))
            t = t[m.end():].strip()
    # "[특가] 20% 할인 ..." 처럼 중간에 나오는 표현
    if pct is None:
        m = re.search(r"(\d{1,3})\s*%\s*할인", t)
        if m:
            pct = int(m.group(1))

    if pct is not None and not (1 <= pct <= 95):
        pct = None
    return t, pct


def extract_price_and_clean_title(raw_title: str, fallback_price: int | None = None):
    """
    반환: (정리된 제목, 가격(원) 또는 None)
    제목에서 확인되는 가격만 사용하고, 없으면 fallback_price를 쓴다.
    """
    t = raw_title.strip()
    price = None

    # 1) 괄호로 감싼 마지막 가격: "(49,900원 / 배송 무료)", "(17,900원/무배)", "($11.73 / (약: 16,879원))"
    m = re.search(r"\([^()]*?([\d,]+)\s*원[^()]*?\)\s*$", t)
    if m and ("약" in t[m.start():] or "/" in t[m.start():] or "원/" in t[m.start():]
              or "원 " in t[m.start():] or ")" in t[m.start():]):
        # "(...)" 안에 원화 가격이 마지막으로 들어있는 경우
        price = parse_int(m.group(1))
        t = t[:m.start()].strip()

    # 2) "12990원 무배" / "15,480원" 처럼 괄호 없이 끝나는 가격
    if price is None:
        m = re.search(r"(?:^|[\s(])([\d,]{3,9})\s*원\s*(?:/|무배|무료|배송|$)", t)
        if m:
            price = parse_int(m.group(1))
            t = (t[:m.start()] + " " + t[m.end():]).strip()

    # 3) 괄호 안에 "$11.73 / (약: 16,879원)" 처럼 '약:' 원화 환산만 있는 경우
    if price is None:
        m = re.search(r"약\s*:?\s*([\d,]+)\s*원", t)
        if m:
            price = parse_int(m.group(1))
            t = re.sub(r"\s*\(\s*\$[^()]*\(\s*약[^()]*\)\s*\)\s*$", "", t).strip()

    # 4) 남아 있는 괄호 가격 (예: "(4,000원) (무배)")
    if price is None:
        m = re.search(r"\(\s*([\d,]+)\s*원\s*\)", t)
        if m:
            price = parse_int(m.group(1))
            t = (t[:m.start()] + t[m.end():]).strip()

    if price is None:
        price = fallback_price

    # 제목 꼬리에 남는 할인 표현·배송 표현 정리
    t = re.sub(r"\s*\d{1,3}\s*%\s*할인\s*$", "", t).strip()
    t = re.sub(r"\s*/\s*(?:배송\s*)?(?:무료|무배)\s*$", "", t).strip()
    t = re.sub(r"\s*\(\s*(?:배송\s*)?(?:무료|무배)\s*\)\s*$", "", t).strip()
    t = re.sub(r"\s*\(\s*\)\s*$", "", t).strip()
    t = re.sub(r"\s+", " ", t).strip(" -/·")
    return t, price


def detect_mall(raw_title: str, extra: str | None = None) -> str | None:
    """제목 앞머리 [쇼핑몰] 또는 '네이버)' 패턴, 보조 필드에서 쇼핑몰 이름을 찾는다."""
    candidates: list[str] = []

    # [쿠팡] ... / [쿠팡 톡딜] ... / [G마켓] ...
    for m in re.finditer(r"\[([^\[\]]{1,20})\]", raw_title):
        candidates.append(m.group(1).strip())

    # "네이버) ..." / "지마켓) ..." / "샵밥) ..."
    m = re.match(r"^\s*([가-힣A-Za-z0-9]{2,10})\s*\)", raw_title)
    if m:
        candidates.append(m.group(1).strip())

    if extra:
        candidates.append(extra.strip())

    for c in candidates:
        key = c.strip()
        if key in MALL_MAP:
            return MALL_MAP[key]
        low = key.lower()
        if low in MALL_MAP:
            return MALL_MAP[low]
    return None


def store_badge_for(mall: str | None) -> str:
    if mall == "쿠팡":
        return "쿠팡"
    if mall == "무신사":
        return "무신사"
    return "기타 쇼핑몰"


def strip_mall_prefix(title: str) -> str:
    """제목 앞에 붙은 쇼핑몰 표기([쿠팡], [G마켓], 네이버) …)를 떼어낸다."""
    m = re.match(r"^\s*\[([^\[\]]{1,20})\]\s*", title)
    if m:
        key = m.group(1).strip()
        if key in MALL_MAP or key.lower() in MALL_MAP:
            return title[m.end():].strip()
    m = re.match(r"^\s*([가-힣A-Za-z0-9]{2,10})\s*\)\s*", title)
    if m:
        key = m.group(1).strip()
        if key in MALL_MAP or key.lower() in MALL_MAP:
            return title[m.end():].strip()
    return title


def kw_category(title: str) -> str | None:
    t = title.lower()
    for cat, keywords in PRE_CHECK_CATEGORY:
        for kw in keywords:
            if kw.lower() in t:
                return cat
    for cat, keywords in KEYWORD_CATEGORY:
        for kw in keywords:
            if kw.lower() in t:
                return cat
    return None


PET_KW = ("고양이", "강아지", "반려동물", "애완", "펫")
# 원본 게시판 분류가 엇갈리기 쉬운 카테고리 — 이 경우에만 제목 키워드로 교정한다.
OVERRIDE_MAPPED_CATS = {"생활용품", "생활/식품", "출산/육아", "디지털/가전", "가전"}


def classify_category(raw_cat: str | None, title: str) -> str:
    t = title.lower()
    if any(k in t for k in PET_KW):
        return "기타"

    raw_key = raw_cat.strip() if raw_cat else ""
    mapped = HOTDEALS_CAT_MAP.get(raw_key)
    kw = kw_category(title)

    if mapped is None or mapped == "기타":
        return kw or "기타"
    if raw_key in OVERRIDE_MAPPED_CATS and kw and kw != mapped:
        # 원본 게시판 분류가 엉뚱한 경우(예: 닭날개→디지털/가전) 제목 키워드로 교정
        return kw
    if mapped == "패션·뷰티" and kw in ("자취·생필품", "식품"):
        # 의류 게시판에 올라온 생활용품(문풍지 등) 교정
        return kw
    return mapped


def detect_status(title: str) -> str:
    for kw in SOLD_OUT_KW:
        if kw in title:
            return "soldout"
    for kw in ENDED_KW:
        if kw in title and not any(x in title for x in ("종료일", "까지")):
            # '종료'/'마감' 이 제목에 있으면 종료된 딜로 본다 (원문 표기 기준)
            return "ended"
    return "active"


def _norm_match_text(s: str | None) -> str:
    return re.sub(r"\s+", "", str(s or "")).lower()


def load_posted_exclude() -> list[dict]:
    """Threads 기게시 제외 목록(posted_exclude.json)을 읽는다. 없거나 깨지면 빈 목록."""
    if not POSTED_EXCLUDE_PATH.exists():
        return []
    try:
        raw = json.loads(POSTED_EXCLUDE_PATH.read_text(encoding="utf-8"))
    except Exception as e:  # noqa: BLE001
        print(f"  ! {POSTED_EXCLUDE_PATH.name} 읽기 실패(무시): {e}", file=sys.stderr)
        return []
    items = raw.get("items") if isinstance(raw, dict) else raw
    if not isinstance(items, list):
        return []
    rules: list[dict] = []
    for it in items:
        if not isinstance(it, dict):
            continue
        kws = it.get("keywords") or []
        if isinstance(kws, str):
            kws = [kws]
        kws = [str(k) for k in kws if str(k).strip()]
        if not kws:
            continue
        price = it.get("price")
        try:
            price = int(price) if price is not None and str(price).strip() != "" else None
        except (TypeError, ValueError):
            price = None
        rules.append({"label": it.get("label") or " ".join(kws), "keywords": kws, "price": price})
    return rules


def is_posted_excluded(deal: dict, rules: list[dict]) -> bool:
    """키워드가 모두 제목에 있고 가격이 일치(규칙에 가격이 있으면)하면 기게시 딜로 본다."""
    title = _norm_match_text(deal.get("title"))
    for r in rules:
        if not all(_norm_match_text(k) in title for k in r["keywords"]):
            continue
        rp = r.get("price")
        if rp is not None and int(deal.get("price") or 0) != rp:
            continue
        return True
    return False


def is_crazy_deal(d: dict) -> bool:
    """🔥 미친특가(스크롤 멈추는 초특가) 판정."""
    price = int(d.get("price") or 0)
    disc = d.get("discount_pct")
    disc = float(disc) if disc is not None else -1.0
    cat = d.get("category")
    if price <= 0:
        return False
    return (
        (bool(d.get("is_lowest_ever")) and price <= CRAZY_LOWEST_MAX_PRICE)
        or (disc >= CRAZY_DISCOUNT_PCT and price <= CRAZY_DISCOUNT_MAX_PRICE)
        or (price <= CRAZY_CHEAP_MAX_PRICE and cat in CRAZY_CHEAP_CATS)
    )


def product_key(title: str) -> str:
    """중복 판별용 핵심 상품명 키."""
    t = title.lower()
    t = re.sub(r"\[[^\]]*\]", " ", t)
    t = re.sub(r"\([^)]*\)", " ", t)
    t = re.sub(r"\d[\d,]*\s*원", " ", t)
    t = re.sub(r"무배|무료배송|배송무료|배송 무료|무료", " ", t)
    t = re.sub(r"[^0-9a-z가-힣]+", "", t)
    return t[:48]


STOP_TOKENS = {
    "정품", "특가", "할인", "무배", "무료", "배송", "국내산", "공식", "최대", "라이브",
    "한정", "혜택가", "세일", "기획", "증정", "사은품", "미니", "대용량", "쿠폰", "가격",
    "추천", "인기", "신상", "베스트", "무료배송", "단독", "공식몰",
}
_UNIT_RE = re.compile(r"^\d+(?:g|kg|ml|l|개|팩|입|봉|매|장|캔|병|포|정|구|호|cm|mm|m|gb|tb)?$")


def title_tokens(title: str) -> set[str]:
    t = title.lower()
    t = re.sub(r"\[[^\]]*\]", " ", t)
    t = re.sub(r"\([^)]*\)", " ", t)
    t = re.sub(r"[^0-9a-z가-힣]+", " ", t)
    out: set[str] = set()
    for tok in t.split():
        if len(tok) < 2:
            continue
        if _UNIT_RE.fullmatch(tok):
            continue
        if tok in STOP_TOKENS:
            continue
        out.add(tok)
    return out


def is_similar(a: set[str], b: set[str]) -> bool:
    """같은 상품·같은 브랜드 반복을 막기 위한 유사도 판정."""
    if not a or not b:
        return False
    inter = len(a & b)
    union = len(a | b)
    if union and inter / union >= 0.5:
        return True
    return inter >= 2


# ────────────────────────────── 소스 파서 ──────────────────────────────
def parse_hotdeals_feed(xml_text: str) -> tuple[list[dict], dict]:
    root = ET.fromstring(xml_text)
    items = root.findall(".//item")
    out: list[dict] = []

    for it in items:
        raw_title = clean_text(it.findtext("title") or "")
        link = (it.findtext("link") or "").strip()
        pub = (it.findtext("pubDate") or "").strip()
        desc = clean_text(it.findtext("description") or "")
        cat_raw = clean_text(it.findtext("category") or "")

        parts = [p.strip() for p in desc.split("·")] if desc else []
        source_name = parts[0] if parts else ""
        if not cat_raw and len(parts) > 1:
            cat_raw = parts[1]

        posted = parse_rfc822_kst(pub)
        if not posted:
            continue

        title_no_disc, discount = split_discount(raw_title)
        title, price = extract_price_and_clean_title(title_no_disc)
        if price is None or price <= 0:
            continue
        if not title:
            continue
        # 해외 달러 가격만 있는 글(원화 환산 없음)은 제외
        if "$" in raw_title and "원" not in raw_title:
            continue

        mall = detect_mall(raw_title)
        title = strip_mall_prefix(title)
        category = classify_category(cat_raw, title)
        status = detect_status(title)

        out.append({
            "source_id": "hotdeals",
            "platform": "핫딜알림",
            "source_name": source_name or "커뮤니티 핫딜",
            "source_cat": cat_raw,
            "title_raw": raw_title,
            "title": title,
            "price": price,
            "discount_pct": discount,
            "mall": mall,
            "store_badge": store_badge_for(mall),
            "category": category,
            "status": status,
            "is_lowest_ever": False,
            "lowest_price": None,
            "lowest_basis": None,
            "price_context": None,
            "url": link,            # 상세 페이지에서 '원본 딜 보기' 링크로 교체됨
            "detail_url": link,
            "image": None,          # 상세 페이지의 대표 썸네일(있으면 채움)
            "dudeoji_url": None,
            "posted_at": to_iso_kst(posted),
            "_posted": posted,
            "_key": product_key(title),
            "_needs_detail": bool(link),
        })

    meta = {"fetched": len(items), "parsed": len(out)}
    return out, meta


DUDE_LOW_LABEL = "기록상 최저"


def parse_dudeoji_feed(xml_text: str) -> tuple[list[dict], dict]:
    root = ET.fromstring(xml_text)
    items = root.findall(".//item")
    out: list[dict] = []

    for it in items:
        raw_title = clean_text(it.findtext("title") or "")
        link = (it.findtext("link") or "").strip()
        pub = (it.findtext("pubDate") or "").strip()
        desc = clean_text(it.findtext("description") or "")
        enc = it.find("enclosure")
        enclosure_img = (enc.attrib.get("url") or "").strip() if enc is not None else ""
        if not enclosure_img.startswith("http"):
            enclosure_img = ""

        posted = parse_rfc822_kst(pub)
        if not posted:
            continue

        # description 예시:
        #  "12,090원, 기록상 최저, 쿠팡, 출처: 시티 핫딜정보"
        #  "9,780원, 11st, 출처: 시티 핫딜정보"
        parts = [p.strip() for p in desc.split(", ") if p.strip()]
        desc_price = None
        label = None
        mall_from_desc = None
        source_name = ""
        for i, p in enumerate(parts):
            if i == 0:
                m = re.match(r"^([\d,]+)\s*원$", p)
                if m:
                    desc_price = parse_int(m.group(1))
                    continue
            if p.startswith("출처:"):
                source_name = p.replace("출처:", "").strip()
                continue
            if p in MALL_MAP or p.lower() in MALL_MAP:
                mall_from_desc = MALL_MAP.get(p) or MALL_MAP.get(p.lower())
                continue
            if label is None and p:
                label = p

        title_no_disc, discount = split_discount(raw_title)
        title, price = extract_price_and_clean_title(title_no_disc, fallback_price=desc_price)
        if price is None or price <= 0:
            continue
        if not title:
            continue

        mall = detect_mall(raw_title, extra=mall_from_desc)
        title = strip_mall_prefix(title)
        category = classify_category(None, title)
        status = detect_status(title)

        is_low = label == DUDE_LOW_LABEL
        out.append({
            "source_id": "dudeoji",
            "platform": "핫딜 두더지",
            "source_name": source_name or "핫딜 두더지",
            "source_cat": "",
            "title_raw": raw_title,
            "title": title,
            "price": price,
            "discount_pct": discount,
            "mall": mall,
            "store_badge": store_badge_for(mall),
            "category": category,
            "status": status,
            "is_lowest_ever": is_low,
            "lowest_price": price if is_low else None,
            "lowest_basis": "핫딜 두더지 기록상 최저" if is_low else None,
            "price_context": label,
            "url": link,
            "detail_url": link,
            "image": enclosure_img or None,
            "dudeoji_url": link,
            "posted_at": to_iso_kst(posted),
            "_posted": posted,
            "_key": product_key(title),
            "_needs_detail": False,
        })

    meta = {"fetched": len(items), "parsed": len(out)}
    return out, meta


# ────────────────────────────── 상세 페이지 (원본 딜 링크 + 대표 썸네일) ──────────────────────────────
def extract_hero_image(page: str) -> str | None:
    """
    핫딜알림 상세 페이지의 대표 썸네일(‘dx-thumb’ 안의 deal-image)만 추출한다.
    추천 상품 섬네일·사이드바 광고 이미지(coupangcdn 등)는 절대 건드리지 않는다.
    ”og:image”는 브랜드 문구가 박힌 카드 이미지라서 사용하지 않는다.
    """
    i = page.find('class="dx-thumb"')
    if i < 0:
        return None
    seg = page[i:i + 80000]
    m = re.search(r'<img[^>]*class="deal-image"[^>]*>', seg)
    if not m:
        for im in re.finditer(r'<img[^>]*>', seg[:20000]):
            if 'class="deal-image"' in im.group(0):
                m = im
                break
    if not m:
        return None

    tag = m.group(0)
    url = None
    srcset = re.search(r'srcSet="([^"]+)"', tag) or re.search(r'srcset="([^"]+)"', tag)
    if srcset:
        cands = {}
        for part in H.unescape(srcset.group(1)).split(","):
            mm = re.search(r"(\S+)\s+(\d+)w", part.strip())
            if mm:
                cands[int(mm.group(2))] = mm.group(1)
        for w in (384, 640, 256, 128, 750, 1080):
            if w in cands:
                url = cands[w]
                break
        if url is None and cands:
            url = cands[sorted(cands)[0]]
    if url is None:
        src = re.search(r'src="([^"]+)"', tag)
        if src:
            url = H.unescape(src.group(1))
    if not url:
        return None

    url = url.strip()
    if url.startswith("/"):
        url = "https://www.hotdeals.kr" + url
    if not url.startswith("http") or "app-icon" in url:
        return None
    return url


def fetch_detail(detail_url: str) -> tuple[str | None, str | None]:
    """상세 페이지 1회 요청으로 원본 딜 링크와 대표 썸네일을 함께 가져온다."""
    try:
        page = fetch_text(detail_url, timeout=DETAIL_TIMEOUT)
    except Exception as e:  # noqa: BLE001
        print(f"  ! 상세 페이지 실패 {detail_url}: {e}", file=sys.stderr)
        return None, None

    src_url = None
    m = re.search(r'href="([^"]+)"[^>]*>\s*원본 딜 보기\s*</a>', page)
    if not m:
        m = re.search(r'class="dx-secondary"\s+href="([^"]+)"', page)
    if m:
        url = H.unescape(m.group(1)).strip()
        if url.startswith("http"):
            src_url = url

    return src_url, extract_hero_image(page)


def load_cache() -> dict:
    try:
        data = json.loads(CACHE_PATH.read_text(encoding="utf-8"))
        items = data.get("items")
        if isinstance(items, dict):
            return items
    except Exception:  # noqa: BLE001
        pass
    return {}


def save_cache(items: dict, now: datetime) -> None:
    pruned = dict(sorted(items.items(), key=lambda kv: kv[1].get("ts", ""), reverse=True)[:MAX_CACHE_ITEMS])
    payload = {
        "updated_at": to_iso_kst(now),
        "count": len(pruned),
        "items": pruned,
    }
    tmp = CACHE_PATH.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    tmp.replace(CACHE_PATH)
    print(f"  → {CACHE_PATH.name} 갱신 ({len(pruned)}건 캐시)")


# ────────────────────────────── 병합 · 선별 ──────────────────────────────
def merge_candidates(cands: list[dict]) -> list[dict]:
    """같은 상품이 여러 소스/게시판에 중복으로 올라온 경우 하나로 합친다."""
    groups: dict[str, list[dict]] = defaultdict(list)
    order: list[str] = []
    for c in cands:
        k = c["_key"] or f"__x{c['detail_url']}"
        if k not in groups:
            order.append(k)
        groups[k].append(c)

    merged: list[dict] = []
    for k in order:
        g = sorted(groups[k], key=lambda x: (x["source_id"] != "hotdeals", -x["_posted"].timestamp()))
        primary = dict(g[0])
        others = g[1:]
        for o in others:
            if primary["mall"] is None and o.get("mall"):
                primary["mall"] = o["mall"]
                primary["store_badge"] = store_badge_for(o["mall"])
            if o.get("is_lowest_ever") and not primary.get("is_lowest_ever"):
                primary["is_lowest_ever"] = True
                primary["lowest_price"] = o.get("lowest_price")
                primary["lowest_basis"] = o.get("lowest_basis")
            if not primary.get("price_context") and o.get("price_context"):
                primary["price_context"] = o["price_context"]
            if not primary.get("dudeoji_url") and o.get("dudeoji_url"):
                primary["dudeoji_url"] = o["dudeoji_url"]
            if not primary.get("image") and o.get("image"):
                primary["image"] = o["image"]
            # 원본 커뮤니티 출처가 비어있으면 다른 레코드에서 보충
            if (not primary.get("source_name") or primary["source_name"] == "커뮤니티 핫딜") and o.get("source_name"):
                primary["source_name"] = o["source_name"]
        # 대표 레코드가 dudeoji 라도, 같은 그룹에 hotdeals 레코드가 있으면 hotdeals를 대표로
        primary["_sources"] = sorted({x["platform"] for x in g})
        merged.append(primary)
    return merged


def select_deals(cands: list[dict], max_deals: int = MAX_DEALS) -> list[dict]:
    """카테고리 쿼터와 유사 상품 제거를 적용해 신선한 딜을 고른다."""
    quota = {"식품": 9, "디지털·가전": 8, "자취·생필품": 6, "패션·뷰티": 4, "기타": 3}
    # 쿼터 합이 max_deals 와 다르면 비율대로 다시 나눈다
    total_q = sum(quota.values())
    if total_q != max_deals:
        quota = {k: max(1, round(v * max_deals / total_q)) for k, v in quota.items()}

    by_cat: dict[str, list[dict]] = defaultdict(list)
    for c in cands:
        by_cat[c["category"]].append(c)
    for c in by_cat:
        by_cat[c].sort(key=lambda x: x["_posted"], reverse=True)

    selected: list[dict] = []
    picked_tokens: dict[str, list[set[str]]] = defaultdict(list)
    picked_ids: set[int] = set()

    def try_add(d: dict) -> bool:
        toks = title_tokens(d["title"])
        # 상품명이라 부르기 민망한 공란형 제목(예: "라이브 한정 혜택가")은 건너뛴다
        if len(toks) == 0 and re.search(r"(라이브|혜택가|특가|세일)\s*$", d["title"]):
            return False
        if any(is_similar(toks, other) for other in picked_tokens[d["category"]]):
            return False
        selected.append(d)
        picked_tokens[d["category"]].append(toks)
        picked_ids.add(id(d))
        return True

    # 1) 원문이 '역대 최저'로 검증한 딜과 🔥 미친특가(초특가)는 먼저 확보
    #    (미친특가 → 역대최저 → 최신순)
    for cat in CATEGORIES:
        priority = sorted(
            (d for d in by_cat[cat] if d.get("is_lowest_ever") or is_crazy_deal(d)),
            key=lambda x: (0 if is_crazy_deal(x) else 1, 0 if x.get("is_lowest_ever") else 1, -x["_posted"].timestamp()),
        )
        for d in priority:
            if len(selected) >= max_deals:
                break
            if try_add(d):
                by_cat[cat].remove(d)

    # 2) 카테고리 쿼터 순환 선택
    while len(selected) < max_deals:
        progressed = False
        for cat in CATEGORIES:
            if len(selected) >= max_deals:
                break
            used = sum(1 for s in selected if s["category"] == cat)
            limit = quota.get(cat, 3)
            while by_cat[cat] and used < limit:
                d = by_cat[cat].pop(0)
                if try_add(d):
                    used += 1
                    progressed = True
                    break
        if not progressed:
            break

    # 3) 쿼터를 못 채웠으면 남은 후보로 더 채운다
    if len(selected) < max_deals:
        rest = sorted(
            (d for c in CATEGORIES for d in by_cat[c]),
            key=lambda x: x["_posted"],
            reverse=True,
        )
        for d in rest:
            if len(selected) >= max_deals:
                break
            try_add(d)

    selected.sort(key=lambda x: x["_posted"], reverse=True)
    return selected


# ────────────────────────────── 메인 ──────────────────────────────
def build_dataset(write_cache: bool = True) -> dict:
    t0 = now_kst()
    print(f"[{t0.isoformat(timespec='seconds')}] 핫딜탐지기 수집 시작 · 브랜드: {BRAND}")

    all_cands: list[dict] = []
    source_meta: list[dict] = []

    for feed in FEEDS:
        meta = {"id": feed["id"], "name": feed["name"], "url": feed["url"]}
        try:
            text = fetch_text(feed["url"])
            if feed["id"] == "hotdeals":
                items, stat = parse_hotdeals_feed(text)
            else:
                items, stat = parse_dudeoji_feed(text)
            meta.update(stat)
            meta["ok"] = True
            print(f"  · {feed['name']}: fetched={stat['fetched']} parsed={stat['parsed']}")
            all_cands.extend(items)
        except Exception as e:  # noqa: BLE001
            meta["ok"] = False
            meta["error"] = str(e)[:200]
            print(f"  ! {feed['name']} 실패: {e}", file=sys.stderr)
        source_meta.append(meta)
        time.sleep(DETAIL_PAUSE_SEC)

    if not all_cands:
        raise RuntimeError("모든 소스에서 딜을 가져오지 못했습니다.")

    # 1) 중복 병합
    merged = merge_candidates(all_cands)

    # 2) 신선도 필터: MAX_AGE_HOURS 이내
    cutoff = t0 - timedelta(hours=MAX_AGE_HOURS)
    fresh = [d for d in merged if d["_posted"] >= cutoff]
    if len(fresh) < 10:
        cutoff = t0 - timedelta(hours=MAX_AGE_HOURS * 2)
        fresh = [d for d in merged if d["_posted"] >= cutoff]
    fresh = [d for d in fresh if d["status"] != "ended"]
    fresh.sort(key=lambda x: x["_posted"], reverse=True)

    # 2.5) 이미 Threads에 게시한 딜은 제외 (posted_exclude.json)
    posted_rules = load_posted_exclude()
    excluded = [d for d in fresh if is_posted_excluded(d, posted_rules)]
    if excluded:
        print("  · Threads 기게시 제외: " + ", ".join(d["title"][:40] for d in excluded))
    fresh = [d for d in fresh if not is_posted_excluded(d, posted_rules)]

    # 3) 선별
    picked = select_deals(fresh, MAX_DEALS)

    # 4) 상세 페이지에서 원본 딜 링크 + 대표 썸네일 확보 (딜당 1회, 간격 두고)
    #    이미 받아 둔 딜은 image_cache.json 에서 재사용 → 반복 실행 시 요청 최소화
    cache = load_cache()
    cache_dirty = False
    detail_calls = 0
    cached_hits = 0
    for d in picked:
        detail_url = d.get("detail_url") or ""
        cached = cache.get(detail_url) if detail_url else None

        if d.get("_needs_detail") and detail_url:
            if cached and cached.get("url"):
                # 캐시 적중: 상세 페이지를 다시 요청하지 않는다
                d["url"] = cached.get("url") or d["url"]
                if cached.get("image"):
                    d["image"] = cached.get("image")
                cached_hits += 1
                continue
            if detail_calls >= MAX_DETAIL_FETCH:
                continue
            if detail_calls > 0:
                time.sleep(DETAIL_PAUSE_SEC)
            detail_calls += 1
            src, image = fetch_detail(detail_url)
            if src:
                d["url"] = src
            if image:
                d["image"] = image
            cache[detail_url] = {
                "url": d["url"],
                "image": d.get("image"),
                "ts": to_iso_kst(now_kst()),
            }
            cache_dirty = True
        elif detail_url and d.get("image") and detail_url not in cache:
            # 핫딜 두더지 RSS enclosure 등에서 온 썸네일도 캐시에 저장
            cache[detail_url] = {
                "url": d["url"],
                "image": d.get("image"),
                "ts": to_iso_kst(now_kst()),
            }
            cache_dirty = True

    print(f"  · 상세 페이지 요청 {detail_calls}건 · 캐시 재사용 {cached_hits}건")

    # 5) 출력용 레코드 정리
    deals = []
    for d in picked:
        uid = hashlib.md5((d["detail_url"] + "|" + d["title"]).encode("utf-8")).hexdigest()[:8]
        deals.append({
            "id": "hd_" + uid,
            "title": d["title"],
            "price": d["price"],
            "discount_pct": d["discount_pct"],
            "mall": d["mall"],
            "store_badge": d["store_badge"],
            "category": d["category"],
            "is_lowest_ever": bool(d["is_lowest_ever"]),
            "lowest_price": d["lowest_price"],
            "lowest_basis": d["lowest_basis"],
            "price_context": d["price_context"],
            "status": d["status"],
            "source_name": d["source_name"],
            "platform": d["platform"],
            "url": d["url"],
            "detail_url": d["detail_url"],
            "image": d.get("image") or None,
            "posted_at": d["posted_at"],
            "is_jachi": d["category"] == "자취·생필품",
        })

    # 6) '역대 최저' 표기 정리: 원문이 명시하지 않았으면 절대 붙이지 않는다
    for d in deals:
        if not d["is_lowest_ever"]:
            d["lowest_price"] = None
            d["lowest_basis"] = None

    used = {
        "hotdeals": sum(1 for d in picked if "핫딜알림" in d.get("_sources", ["핫딜알림"])),
        "dudeoji": sum(1 for d in picked if "핫딜 두더지" in d.get("_sources", [])),
    }
    for sm in source_meta:
        sm["used"] = used.get(sm["id"], 0)

    now = now_kst()
    if write_cache and cache_dirty:
        save_cache(cache, now)

    return {
        "brand": BRAND,
        "tagline": "역대 최저일 때만 올리는 진짜 핫딜",
        "updated_at": to_iso_kst(now),
        "updated_at_utc": now.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "disclosure": "이 페이지는 쿠팡 파트너스 활동의 일환으로, 이에 따른 일정액의 수수료를 제공받습니다.",
        "sources": source_meta,
        "posted_exclude": posted_rules,
        "count": len(deals),
        "deals": deals,
    }


def write_outputs(dataset: dict) -> None:
    json_path = SITE_DIR / "deals.json"
    js_path = SITE_DIR / "data.js"

    payload = json.dumps(dataset, ensure_ascii=False, indent=2)
    tmp_json = json_path.with_suffix(".json.tmp")
    tmp_json.write_text(payload + "\n", encoding="utf-8")
    tmp_json.replace(json_path)

    js = (
        "// 자동 생성 파일 — collect_deals.py 가 갱신합니다. 직접 수정하지 마세요.\n"
        "window.HOTDEAL_DATA = " + json.dumps(dataset, ensure_ascii=False) + ";\n"
    )
    tmp_js = js_path.with_suffix(".js.tmp")
    tmp_js.write_text(js, encoding="utf-8")
    tmp_js.replace(js_path)
    print(f"  → {json_path.name} / {js_path.name} 갱신 완료 ({dataset['count']}개 딜)")


def main() -> int:
    ap = argparse.ArgumentParser(description="핫딜탐지기 수집기")
    ap.add_argument("--dry-run", action="store_true", help="파일을 쓰지 않고 결과만 출력")
    args = ap.parse_args()

    try:
        dataset = build_dataset(write_cache=not args.dry_run)
    except Exception as e:  # noqa: BLE001
        print(f"수집 실패 — 기존 파일을 유지합니다: {e}", file=sys.stderr)
        return 1

    if dataset["count"] < MIN_DEALS_OK:
        print(
            f"수집된 딜이 너무 적습니다({dataset['count']}개 < {MIN_DEALS_OK}개) — "
            "기존 파일을 유지합니다.",
            file=sys.stderr,
        )
        return 1

    if args.dry_run:
        print(json.dumps(dataset, ensure_ascii=False, indent=2)[:4000])
        return 0

    write_outputs(dataset)
    return 0


if __name__ == "__main__":
    sys.exit(main())
