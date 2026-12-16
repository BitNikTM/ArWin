import asyncio
import base64
import hashlib
import hmac
import json
import logging
import os
import secrets
import signal
import sqlite3
import time
import uuid
from contextlib import contextmanager
from decimal import ROUND_FLOOR, Decimal
from urllib.parse import quote, urlparse

import aiohttp
from aiohttp import web

APP_ID = "3d633291-a9b4-4d7f-a8c4-f3fc5e825077"  # ID мини-приложения со страницы /[server]/apps/[id]
APP_TOKEN = "APP_TOKEN"  # секретный токен приложения, выдаётся один раз при создании
CARD_ID = "CARD_ID"  # ID карты кассы (Кошелёк → Поделиться картой)
CARD_TOKEN = "CARD_TOKEN"  # токен карты кассы, им же подписываются вебхуки
PUBLIC_URL = "https://casino.midnight-service.ru"  # внешний адрес приложения (https, порт 443), на него придут вебхуки оплаты
HOST = "127.0.0.1"  # адрес, на котором слушает aiohttp (снаружи закрывает nginx или Caddy)
PORT = 8095  # порт aiohttp
DEV_MODE = False  # True только для локальной проверки: вход без SPWorlds, пополнение и вывод без реальных денег

ADMIN_ACCOUNT_IDS = []  # accountId игроков, которым видна админка; свой accountId виден в логе при входе
TG_BOT_TOKEN = ""  # токен Telegram-бота для уведомлений, пусто — уведомления выключены
TG_CHAT_ID = ""  # чат, куда бот шлёт уведомления
NOTIFY_WIN_FROM = 500  # уведомлять о выигрышах от этой суммы выплаты в АР
NOTIFY_FREE_BANK_BELOW = 2000  # уведомлять, когда свободных АР в кассе меньше этого числа

SPW_API = "https://spworlds.ru/api/public"  # базовый адрес API SPWorlds
AUTH_MAX_AGE = 3600  # сколько секунд подписанные данные игрока считаются свежими, 0 отключает проверку
SESSION_TTL = 12 * 3600  # время жизни сессии в секундах
SESSIONS_PER_PLAYER = 5  # сколько сессий одного игрока хранить одновременно
MIN_BET = 1  # минимальная ставка в АР
MAX_BET = 1000  # максимальная ставка в АР
DEPOSIT_MIN = 1  # минимальное пополнение в АР
DEPOSIT_MAX = 9999  # максимальное пополнение в АР (API SPWorlds не даёт больше 10000 за счёт)
WITHDRAW_MIN = 1  # минимальный вывод в АР
SPIN_COOLDOWN = 1.0  # минимальный интервал между спинами одного игрока в секундах
DEPOSIT_COOLDOWN = 3.0  # минимальный интервал между созданием счетов одного игрока в секундах
WITHDRAW_COOLDOWN = 5.0  # минимальный интервал между выводами одного игрока в секундах
CARDS_COOLDOWN = 2.0  # минимальный интервал между запросами списка карт в секундах
MAX_OPEN_DEPOSITS = 5  # сколько неоплаченных счетов за последний час может быть у игрока
HISTORY_LIMIT = 10  # сколько последних операций каждого вида показывать игроку
FEED_LIMIT = 20  # сколько последних спинов всех игроков отдавать в ленту
BANK_CACHE_TTL = 30  # сколько секунд держать баланс карты кассы без нового запроса к SPWorlds
DEV_BANK = 100000  # стартовый баланс кассы в DEV_MODE
STUCK_AFTER = 300  # через сколько секунд незавершённый вывод или неоплаченный счёт показывается в админке
WHEEL = [
    (2, 5), (0, 9), (1, 10), (0, 9), (3, 5), (0, 9), (2, 5), (0, 9), (1, 10), (0, 9), (2, 5), (0, 9), (5, 4),
    (0, 9), (2, 5), (0, 9), (1, 10), (0, 9), (3, 5), (0, 9), (2, 5), (0, 9), (1, 10), (0, 9), (2, 5), (0, 8),
]  # сектора колеса по кругу: (целый множитель, вес). Шанс и ширина сектора на экране равны весу, делённому на сумму весов
WITHDRAW_COMMENT = "Вывод из ArWin"  # комментарий к переводу выигрыша
DEPOSIT_ITEM_NAME = "Пополнение ArWin"  # название товара в окне оплаты (3-32 символа)

FILE_NAME = os.path.splitext(os.path.basename(__file__))[0]
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(BASE_DIR, "logs"), exist_ok=True)
os.makedirs(os.path.join(BASE_DIR, "databases"), exist_ok=True)

logging.basicConfig(
    format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
    level=logging.INFO,
    handlers=[
        logging.FileHandler(os.path.join(BASE_DIR, "logs", f"{FILE_NAME}.log"), encoding="utf-8"),
        logging.StreamHandler(),
    ],
)
logger = logging.getLogger(__name__)

DB_PATH = os.path.join(BASE_DIR, "databases", f"{FILE_NAME}.db")
TEMPLATE_PATH = os.path.join(BASE_DIR, "templates", f"{FILE_NAME}.html")
MEDIA_FILES = {
    "logo.webp": os.path.join(BASE_DIR, "photos", f"{FILE_NAME}_logo.webp"),
    "cube.webp": os.path.join(BASE_DIR, "photos", f"{FILE_NAME}_cube.webp"),
}

http_key = web.AppKey("http", aiohttp.ClientSession)
db_key = web.AppKey("db", sqlite3.Connection)

WHEEL_TOTAL = sum(weight for _, weight in WHEEL)
MAX_MULTIPLIER = max(multiplier for multiplier, _ in WHEEL)
CONFIGURED = DEV_MODE or not (
    APP_TOKEN == "APP_TOKEN" or CARD_TOKEN == "CARD_TOKEN" or CARD_ID == "CARD_ID" or set(APP_ID) <= {"0", "-"}
)

last_action: dict[tuple[str, str], float] = {}
bank_cache = {"balance": None, "at": 0.0, "gen": 0}
bank_lock = asyncio.Lock()
background_tasks: set[asyncio.Task] = set()
low_bank_notified = {"value": False}


class ApiError(Exception):
    def __init__(self, message: str, status: int = 400):
        super().__init__(message)
        self.message = message
        self.status = status


class SpwError(ApiError):
    def __init__(self, upstream: int):
        super().__init__("SPWorlds отклонил запрос, попробуйте позже", 502)
        self.upstream = upstream

    @property
    def definitely_rejected(self) -> bool:
        return 400 <= self.upstream < 500 and self.upstream not in (408, 429)


def now() -> int:
    return int(time.time())


@contextmanager
def tx(db: sqlite3.Connection):
    db.execute("BEGIN IMMEDIATE")
    try:
        yield
    except BaseException:
        db.execute("ROLLBACK")
        raise
    db.execute("COMMIT")


def open_db() -> sqlite3.Connection:
    db = sqlite3.connect(DB_PATH, isolation_level=None)
    db.row_factory = sqlite3.Row
    db.execute("PRAGMA journal_mode=WAL")
    db.executescript(
        """
        CREATE TABLE IF NOT EXISTS users (
            account_id TEXT PRIMARY KEY,
            username TEXT NOT NULL,
            minecraft_uuid TEXT,
            balance INTEGER NOT NULL DEFAULT 0 CHECK (balance >= 0),
            created_at INTEGER NOT NULL
        );
        CREATE TABLE IF NOT EXISTS sessions (
            token TEXT PRIMARY KEY,
            account_id TEXT NOT NULL,
            expires_at INTEGER NOT NULL
        );
        CREATE TABLE IF NOT EXISTS deposits (
            id TEXT PRIMARY KEY,
            account_id TEXT NOT NULL,
            amount INTEGER NOT NULL,
            status TEXT NOT NULL,
            payer TEXT,
            paid_amount INTEGER,
            created_at INTEGER NOT NULL,
            paid_at INTEGER
        );
        CREATE TABLE IF NOT EXISTS spins (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            account_id TEXT NOT NULL,
            bet INTEGER NOT NULL,
            sector INTEGER NOT NULL,
            multiplier TEXT NOT NULL,
            payout INTEGER NOT NULL,
            balance_after INTEGER NOT NULL,
            created_at INTEGER NOT NULL
        );
        CREATE TABLE IF NOT EXISTS withdrawals (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            account_id TEXT NOT NULL,
            amount INTEGER NOT NULL,
            card_number TEXT NOT NULL,
            status TEXT NOT NULL,
            error TEXT,
            created_at INTEGER NOT NULL
        );
        CREATE INDEX IF NOT EXISTS spins_account ON spins(account_id, id);
        CREATE INDEX IF NOT EXISTS deposits_account ON deposits(account_id, created_at);
        CREATE INDEX IF NOT EXISTS withdrawals_account ON withdrawals(account_id, id);
        CREATE INDEX IF NOT EXISTS sessions_account ON sessions(account_id, expires_at);
        """
    )
    return db


def js_string(value) -> str:
    if value is None:
        return ""
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, float):
        return str(int(value)) if value.is_integer() else repr(value)
    if isinstance(value, list):
        return ",".join(js_string(item) for item in value)
    if isinstance(value, dict):
        return "[object Object]"
    return str(value)


def check_user(user: dict) -> bool:
    received = user.get("hash")
    if not isinstance(received, str):
        return False
    fields = {key: value for key, value in user.items() if key != "hash"}
    check_string = "\n".join(f"{key}={js_string(fields[key])}" for key in sorted(fields))
    try:
        message = check_string.encode()
        received_bytes = received.encode()
    except UnicodeEncodeError:
        return False
    secret = hashlib.sha256(APP_TOKEN.encode()).digest()
    expected = hmac.new(secret, message, hashlib.sha256).hexdigest().encode()
    return hmac.compare_digest(expected, received_bytes)


def user_is_fresh(user: dict) -> bool:
    if not AUTH_MAX_AGE:
        return True
    stamp = user.get("timestamp")
    if isinstance(stamp, bool) or not isinstance(stamp, (int, float)):
        return False
    if stamp > 1e12:
        stamp /= 1000
    age = time.time() - stamp
    if abs(age) > AUTH_MAX_AGE:
        logger.warning("Устаревшие данные игрока %s: возраст %.0f с", user.get("username"), age)
        return False
    return True


def throttle(account_id: str, action: str, seconds: float):
    moment = time.monotonic()
    if moment - last_action.get((account_id, action), 0) < seconds:
        raise ApiError("Слишком часто, подождите пару секунд", 429)
    last_action[(account_id, action)] = moment


def card_auth() -> str:
    return "Bearer " + base64.b64encode(f"{CARD_ID}:{CARD_TOKEN}".encode()).decode()


async def spw_request(app: web.Application, method: str, path: str, payload: dict | None = None):
    async with app[http_key].request(
        method, f"{SPW_API}{path}", json=payload, headers={"Authorization": card_auth()}
    ) as resp:
        text = await resp.text()
        if resp.status >= 400:
            logger.warning("SPWorlds %s %s ответил %s: %s", method, path, resp.status, text[:300])
            raise SpwError(resp.status)
        if not text:
            return None
        try:
            return json.loads(text)
        except json.JSONDecodeError:
            logger.warning("SPWorlds %s %s вернул не JSON: %s", method, path, text[:300])
            raise SpwError(0)


async def send_telegram(app: web.Application, text: str):
    try:
        async with app[http_key].post(
            f"https://api.telegram.org/bot{TG_BOT_TOKEN}/sendMessage",
            json={"chat_id": TG_CHAT_ID, "text": text, "disable_web_page_preview": True},
        ) as resp:
            if resp.status >= 400:
                logger.warning("Telegram ответил %s: %s", resp.status, (await resp.text())[:200])
    except (aiohttp.ClientError, asyncio.TimeoutError) as error:
        logger.warning("Не удалось отправить уведомление в Telegram: %r", error)


def notify(app: web.Application, text: str):
    if not TG_BOT_TOKEN or not TG_CHAT_ID:
        return
    task = asyncio.create_task(send_telegram(app, f"ArWin\n{text}"))
    background_tasks.add(task)
    task.add_done_callback(background_tasks.discard)


def payout_for(bet: int, multiplier: int) -> int:
    return bet * multiplier


def format_multiplier(multiplier: int) -> str:
    return f"{multiplier}×"


def pick_sector() -> int:
    point = secrets.randbelow(WHEEL_TOTAL)
    for index, (_, weight) in enumerate(WHEEL):
        if point < weight:
            return index
        point -= weight
    return len(WHEEL) - 1


def liabilities(db: sqlite3.Connection) -> int:
    balances = db.execute("SELECT COALESCE(SUM(balance), 0) FROM users").fetchone()[0]
    pending = db.execute(
        "SELECT COALESCE(SUM(amount), 0) FROM withdrawals WHERE status IN ('pending', 'unknown')"
    ).fetchone()[0]
    return int(balances) + int(pending)


def invalidate_bank():
    bank_cache["balance"] = None
    bank_cache["gen"] += 1


async def bank_balance(app: web.Application, force: bool = False) -> int:
    db = app[db_key]
    if DEV_MODE:
        deposited = db.execute("SELECT COALESCE(SUM(paid_amount), 0) FROM deposits WHERE status = 'paid'").fetchone()[0]
        withdrawn = db.execute("SELECT COALESCE(SUM(amount), 0) FROM withdrawals WHERE status = 'done'").fetchone()[0]
        return DEV_BANK + int(deposited) - int(withdrawn)

    def cached():
        if bank_cache["balance"] is not None and time.monotonic() - bank_cache["at"] < BANK_CACHE_TTL:
            return bank_cache["balance"]
        return None

    if not force and cached() is not None:
        return bank_cache["balance"]
    async with bank_lock:
        if not force and cached() is not None:
            return bank_cache["balance"]
        generation = bank_cache["gen"]
        try:
            card = await spw_request(app, "GET", "/card")
        except (aiohttp.ClientError, asyncio.TimeoutError) as error:
            logger.warning("Не удалось получить баланс кассы: %r", error)
            raise ApiError("Не удалось узнать баланс кассы, попробуйте позже", 502)
        except SpwError:
            raise ApiError("Не удалось узнать баланс кассы, попробуйте позже", 502)
        balance = card.get("balance") if isinstance(card, dict) else None
        if isinstance(balance, bool) or not isinstance(balance, (int, float)):
            raise ApiError("Не удалось узнать баланс кассы, попробуйте позже", 502)
        if bank_cache["gen"] == generation:
            bank_cache["balance"] = int(balance)
            bank_cache["at"] = time.monotonic()
        return int(balance)


def max_bet_for(free: int) -> int:
    if MAX_MULTIPLIER <= 1:
        return MAX_BET
    return max(0, min(MAX_BET, max(free, 0) // (MAX_MULTIPLIER - 1)))


async def max_bet_now(app: web.Application) -> int:
    try:
        bank = await bank_balance(app)
    except ApiError:
        return 0
    return max_bet_for(bank - liabilities(app[db_key]))


def create_session(db: sqlite3.Connection, account_id: str) -> str:
    token = secrets.token_urlsafe(32)
    with tx(db):
        db.execute("DELETE FROM sessions WHERE expires_at < ?", (now(),))
        db.execute(
            """
            DELETE FROM sessions WHERE account_id = ? AND token NOT IN (
                SELECT token FROM sessions WHERE account_id = ? ORDER BY expires_at DESC LIMIT ?
            )
            """,
            (account_id, account_id, SESSIONS_PER_PLAYER - 1),
        )
        db.execute(
            "INSERT INTO sessions (token, account_id, expires_at) VALUES (?, ?, ?)",
            (token, account_id, now() + SESSION_TTL),
        )
    return token


def upsert_user(db: sqlite3.Connection, account_id: str, username: str, minecraft_uuid):
    db.execute(
        """
        INSERT INTO users (account_id, username, minecraft_uuid, balance, created_at)
        VALUES (?, ?, ?, 0, ?)
        ON CONFLICT(account_id) DO UPDATE SET username = excluded.username, minecraft_uuid = excluded.minecraft_uuid
        """,
        (account_id, username, minecraft_uuid if isinstance(minecraft_uuid, str) else None, now()),
    )


def is_admin(account_id: str) -> bool:
    return DEV_MODE or account_id in ADMIN_ACCOUNT_IDS


def current_user(request: web.Request) -> sqlite3.Row:
    header = request.headers.get("Authorization", "")
    token = header[7:] if header.startswith("Bearer ") else ""
    if not token:
        raise ApiError("Нужен вход", 401)
    db = request.app[db_key]
    row = db.execute(
        """
        SELECT users.* FROM sessions JOIN users ON users.account_id = sessions.account_id
        WHERE sessions.token = ? AND sessions.expires_at > ?
        """,
        (token, now()),
    ).fetchone()
    if row is None:
        raise ApiError("Сессия истекла, откройте приложение заново", 401)
    return row


def admin_user(request: web.Request) -> sqlite3.Row:
    user = current_user(request)
    if not is_admin(user["account_id"]):
        raise ApiError("Нет доступа", 403)
    return user


async def read_json(request: web.Request) -> dict:
    try:
        data = await request.json()
    except (json.JSONDecodeError, UnicodeDecodeError):
        raise ApiError("Некорректный запрос")
    if not isinstance(data, dict):
        raise ApiError("Некорректный запрос")
    return data


def read_amount(data: dict, key: str, low: int, high: int, label: str) -> int:
    value = data.get(key)
    if isinstance(value, bool) or not isinstance(value, int) or value < low or value > high:
        raise ApiError(f"{label}: от {low} до {high} АР")
    return value


def read_id(data: dict) -> int:
    value = data.get("id")
    if isinstance(value, bool) or not isinstance(value, int) or not 0 < value < 2**62:
        raise ApiError("Некорректный запрос")
    return value


async def user_state(app: web.Application, account_id: str) -> dict:
    db = app[db_key]
    user = db.execute("SELECT username, balance FROM users WHERE account_id = ?", (account_id,)).fetchone()
    spins = db.execute(
        "SELECT bet, multiplier, payout, created_at FROM spins WHERE account_id = ? ORDER BY id DESC LIMIT ?",
        (account_id, HISTORY_LIMIT),
    ).fetchall()
    deposits = db.execute(
        """
        SELECT COALESCE(paid_amount, amount) AS amount, status, COALESCE(paid_at, created_at) AS created_at
        FROM deposits WHERE account_id = ? AND status = 'paid' ORDER BY paid_at DESC LIMIT ?
        """,
        (account_id, HISTORY_LIMIT),
    ).fetchall()
    withdrawals = db.execute(
        "SELECT amount, card_number, status, created_at FROM withdrawals WHERE account_id = ? ORDER BY id DESC LIMIT ?",
        (account_id, HISTORY_LIMIT),
    ).fetchall()
    return {
        "username": user["username"],
        "balance": user["balance"],
        "isAdmin": is_admin(account_id),
        "maxBetNow": await max_bet_now(app),
        "history": [dict(row) for row in spins],
        "deposits": [dict(row) for row in deposits],
        "withdrawals": [dict(row) for row in withdrawals],
    }


def check_low_bank(app: web.Application, free: int):
    if free < NOTIFY_FREE_BANK_BELOW and not low_bank_notified["value"]:
        low_bank_notified["value"] = True
        notify(app, f"В кассе мало свободных АР: {free}. Ставки ограничены до {max_bet_for(free)} АР.")
    elif free >= NOTIFY_FREE_BANK_BELOW:
        low_bank_notified["value"] = False


def security_headers(response: web.StreamResponse):
    response.headers["Content-Security-Policy"] = "frame-ancestors https://spworlds.ru"
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["Referrer-Policy"] = "no-referrer"


@web.middleware
async def error_middleware(request: web.Request, handler):
    try:
        response = await handler(request)
    except ApiError as error:
        response = web.json_response({"error": error.message}, status=error.status)
    except web.HTTPException as error:
        security_headers(error)
        raise
    except Exception:
        logger.exception("Ошибка обработки %s %s", request.method, request.path)
        response = web.json_response({"error": "Ошибка сервера, попробуйте ещё раз"}, status=500)
    security_headers(response)
    return response


async def index(request: web.Request) -> web.Response:
    with open(TEMPLATE_PATH, encoding="utf-8") as file:
        html = file.read()
    return web.Response(text=html, content_type="text/html", headers={"Cache-Control": "no-cache"})


async def media(request: web.Request) -> web.FileResponse:
    path = MEDIA_FILES.get(request.match_info["name"])
    if path is None or not os.path.isfile(path):
        raise web.HTTPNotFound()
    return web.FileResponse(path, headers={"Cache-Control": "public, max-age=86400"})


async def config(request: web.Request) -> web.Response:
    return web.json_response(
        {
            "appId": APP_ID,
            "dev": DEV_MODE,
            "wheel": [{"multiplier": m, "weight": w} for m, w in WHEEL],
            "minBet": MIN_BET,
            "maxBet": MAX_BET,
            "depositMin": DEPOSIT_MIN,
            "depositMax": DEPOSIT_MAX,
            "withdrawMin": WITHDRAW_MIN,
        }
    )


async def auth(request: web.Request) -> web.Response:
    if not CONFIGURED:
        raise ApiError("Приложение ещё не настроено, загляните позже", 503)
    data = await read_json(request)
    user = data.get("user")
    if not isinstance(user, dict) or not isinstance(user.get("accountId"), str) or not user["accountId"]:
        raise ApiError("Нет данных игрока")
    if not check_user(user):
        logger.warning("Подпись данных игрока не совпала: %s", user.get("username"))
        raise ApiError("Не удалось подтвердить игрока", 403)
    if not user_is_fresh(user):
        raise ApiError("Данные входа устарели, откройте приложение заново", 403)
    db = request.app[db_key]
    upsert_user(db, user["accountId"], str(user.get("username") or ""), user.get("minecraftUUID"))
    token = create_session(db, user["accountId"])
    logger.info("Вход: %s, accountId %s", user.get("username"), user["accountId"])
    return web.json_response({"token": token, **await user_state(request.app, user["accountId"])})


async def dev_login(request: web.Request) -> web.Response:
    if not DEV_MODE:
        raise web.HTTPNotFound()
    data = await read_json(request)
    name = str(data.get("username") or "DevPlayer")[:16]
    account_id = f"dev-{name}"
    db = request.app[db_key]
    upsert_user(db, account_id, name, None)
    token = create_session(db, account_id)
    return web.json_response({"token": token, **await user_state(request.app, account_id)})


async def me(request: web.Request) -> web.Response:
    user = current_user(request)
    return web.json_response(await user_state(request.app, user["account_id"]))


async def feed(request: web.Request) -> web.Response:
    current_user(request)
    try:
        after = min(max(int(request.query.get("after", "0")), 0), 2**62)
    except ValueError:
        after = 0
    rows = request.app[db_key].execute(
        """
        SELECT spins.id, users.username, spins.bet, spins.multiplier, spins.payout, spins.created_at
        FROM spins JOIN users ON users.account_id = spins.account_id
        WHERE spins.id > ? ORDER BY spins.id DESC LIMIT ?
        """,
        (after, FEED_LIMIT),
    ).fetchall()
    return web.json_response({"items": [dict(row) for row in rows]})


async def spin(request: web.Request) -> web.Response:
    user = current_user(request)
    data = await read_json(request)
    bet = read_amount(data, "bet", MIN_BET, MAX_BET, "Ставка")
    account_id = user["account_id"]
    throttle(account_id, "spin", SPIN_COOLDOWN)
    bank = await bank_balance(request.app)
    db = request.app[db_key]
    balance = db.execute("SELECT balance FROM users WHERE account_id = ?", (account_id,)).fetchone()["balance"]
    if balance < bet:
        raise ApiError("Недостаточно АР на балансе")
    free = bank - liabilities(db)
    allowed = max_bet_for(free)
    if bet > allowed:
        check_low_bank(request.app, free)
        if allowed < MIN_BET:
            raise ApiError("Касса сейчас не принимает ставки, попробуйте позже", 503)
        raise ApiError(f"Сейчас касса принимает ставки до {allowed} АР")
    sector = pick_sector()
    multiplier = WHEEL[sector][0]
    payout = payout_for(bet, multiplier)
    new_balance = balance - bet + payout
    with tx(db):
        db.execute("UPDATE users SET balance = ? WHERE account_id = ?", (new_balance, account_id))
        db.execute(
            """
            INSERT INTO spins (account_id, bet, sector, multiplier, payout, balance_after, created_at)
            VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            (account_id, bet, sector, format_multiplier(multiplier), payout, new_balance, now()),
        )
    if payout >= NOTIFY_WIN_FROM:
        notify(request.app, f"Крупный выигрыш: {user['username']} поставил {bet} АР, выпало {format_multiplier(multiplier)}, выплата {payout} АР.")
    check_low_bank(request.app, bank - liabilities(db))
    return web.json_response(
        {
            "sector": sector,
            "multiplier": format_multiplier(multiplier),
            "payout": payout,
            **await user_state(request.app, account_id),
        }
    )


async def deposit(request: web.Request) -> web.Response:
    user = current_user(request)
    data = await read_json(request)
    amount = read_amount(data, "amount", DEPOSIT_MIN, DEPOSIT_MAX, "Пополнение")
    account_id = user["account_id"]
    db = request.app[db_key]
    deposit_id = uuid.uuid4().hex
    if DEV_MODE:
        with tx(db):
            db.execute(
                """
                INSERT INTO deposits (id, account_id, amount, status, payer, paid_amount, created_at, paid_at)
                VALUES (?, ?, ?, 'paid', ?, ?, ?, ?)
                """,
                (deposit_id, account_id, amount, user["username"], amount, now(), now()),
            )
            db.execute("UPDATE users SET balance = balance + ? WHERE account_id = ?", (amount, account_id))
        return web.json_response({"id": deposit_id, "code": None, "dev": True})
    if not CONFIGURED:
        raise ApiError("Приложение ещё не настроено, загляните позже", 503)
    throttle(account_id, "deposit", DEPOSIT_COOLDOWN)
    open_count = db.execute(
        "SELECT COUNT(*) FROM deposits WHERE account_id = ? AND status = 'pending' AND created_at > ?",
        (account_id, now() - 3600),
    ).fetchone()[0]
    if open_count >= MAX_OPEN_DEPOSITS:
        raise ApiError("Слишком много неоплаченных счетов, оплатите открытый или подождите час", 429)
    db.execute(
        "INSERT INTO deposits (id, account_id, amount, status, created_at) VALUES (?, ?, ?, 'pending', ?)",
        (deposit_id, account_id, amount, now()),
    )
    try:
        payment = await spw_request(
            request.app,
            "POST",
            "/payments",
            {
                "items": [{"name": DEPOSIT_ITEM_NAME, "count": amount, "price": 1}],
                "redirectUrl": "#MINIAPP",
                "webhookUrl": f"{PUBLIC_URL}/api/webhook/payment",
                "data": deposit_id,
            },
        )
    except (ApiError, aiohttp.ClientError, asyncio.TimeoutError) as error:
        db.execute("UPDATE deposits SET status = 'failed' WHERE id = ? AND status = 'pending'", (deposit_id,))
        if isinstance(error, ApiError):
            raise ApiError("Не удалось создать счёт, попробуйте позже", 502)
        logger.warning("Не удалось создать счёт %s: %r", deposit_id, error)
        raise ApiError("SPWorlds не ответил, попробуйте позже", 502)
    if not isinstance(payment, dict) or not payment.get("code"):
        logger.error("SPWorlds не вернул код оплаты: %s", payment)
        db.execute("UPDATE deposits SET status = 'failed' WHERE id = ? AND status = 'pending'", (deposit_id,))
        raise ApiError("Не удалось создать счёт, попробуйте позже", 502)
    logger.info("Счёт %s на %s АР для %s", deposit_id, amount, user["username"])
    return web.json_response({"id": deposit_id, "code": payment["code"]})


async def client_event(request: web.Request) -> web.Response:
    user = current_user(request)
    data = await read_json(request)
    event = data.get("event")
    if event not in ("openPaymentResponse", "openPaymentError", "paymentResponse", "paymentError"):
        raise ApiError("Некорректный запрос")
    throttle(user["account_id"], f"event:{event}", 0.5)
    detail = str(data.get("detail", ""))[:200].replace("\n", " ")
    logger.info("Событие оплаты от SPWorlds у %s: %s %s", user["username"], event, detail)
    return web.json_response({"ok": True})


async def deposit_status(request: web.Request) -> web.Response:
    user = current_user(request)
    row = request.app[db_key].execute(
        "SELECT status, amount, paid_amount FROM deposits WHERE id = ? AND account_id = ?",
        (request.match_info["deposit_id"], user["account_id"]),
    ).fetchone()
    if row is None:
        raise ApiError("Счёт не найден", 404)
    return web.json_response({"status": row["status"], "amount": row["paid_amount"] or row["amount"]})


def credit_deposit(db: sqlite3.Connection, deposit_id: str, account_id: str, amount: int, payer: str) -> bool:
    with tx(db):
        updated = db.execute(
            "UPDATE deposits SET status = 'paid', payer = ?, paid_amount = ?, paid_at = ? WHERE id = ? AND status IN ('pending', 'failed')",
            (payer, amount, now(), deposit_id),
        ).rowcount
        if updated:
            db.execute("UPDATE users SET balance = balance + ? WHERE account_id = ?", (amount, account_id))
    return bool(updated)


async def payment_webhook(request: web.Request) -> web.Response:
    if not CONFIGURED:
        return web.json_response({"error": "not configured"}, status=503)
    body = await request.read()
    signature = request.headers.get("X-Body-Hash", "")
    expected = base64.b64encode(hmac.new(CARD_TOKEN.encode(), body, hashlib.sha256).digest())
    try:
        signature_ok = hmac.compare_digest(expected, signature.encode())
    except UnicodeEncodeError:
        signature_ok = False
    if not signature_ok:
        logger.warning("Вебхук оплаты с неверной подписью от %s", request.remote)
        return web.json_response({"error": "bad signature"}, status=403)
    try:
        data = json.loads(body)
    except (json.JSONDecodeError, UnicodeDecodeError):
        data = None
    if not isinstance(data, dict):
        logger.warning("Вебхук оплаты с некорректным телом: %s", body[:300])
        return web.json_response({"error": "bad body"}, status=400)
    deposit_id = data.get("data")
    paid_amount = data.get("amount")
    if isinstance(paid_amount, float) and paid_amount.is_integer():
        paid_amount = int(paid_amount)
    db = request.app[db_key]
    row = db.execute("SELECT * FROM deposits WHERE id = ?", (str(deposit_id),)).fetchone()
    if row is None:
        logger.error("Оплата без известного счёта: %s", data)
        notify(request.app, f"Пришла оплата без известного счёта: {data.get('payer')} на {data.get('amount')} АР. Зачислите вручную.")
        return web.json_response({"ok": True})
    if row["status"] == "paid":
        return web.json_response({"ok": True})
    if isinstance(paid_amount, bool) or not isinstance(paid_amount, int) or paid_amount <= 0:
        logger.error("Странная сумма в оплате %s: %s", deposit_id, paid_amount)
        notify(request.app, f"Оплата счёта {deposit_id} пришла со странной суммой {data.get('amount')}. Проверьте вручную.")
        return web.json_response({"ok": True})
    if paid_amount != row["amount"]:
        logger.warning("Счёт %s: ждали %s АР, пришло %s АР", deposit_id, row["amount"], paid_amount)
    if credit_deposit(db, row["id"], row["account_id"], paid_amount, str(data.get("payer") or "")):
        invalidate_bank()
        logger.info("Оплачен счёт %s: %s АР от %s", deposit_id, paid_amount, data.get("payer"))
        notify(request.app, f"Пополнение: {data.get('payer')} на {paid_amount} АР.")
    return web.json_response({"ok": True})


async def player_cards(app: web.Application, username: str) -> list[dict]:
    if DEV_MODE:
        return [{"name": "Тестовая карта", "number": "00000"}]
    if not username:
        raise ApiError("У аккаунта нет ника на сервере, вывод недоступен")
    try:
        cards = await spw_request(app, "GET", f"/accounts/{quote(username, safe='')}/cards")
    except (aiohttp.ClientError, asyncio.TimeoutError):
        raise ApiError("SPWorlds не ответил, попробуйте позже", 502)
    if not isinstance(cards, list):
        return []
    return [
        {"name": str(card.get("name", "")), "number": str(card.get("number", ""))}
        for card in cards
        if isinstance(card, dict) and card.get("number")
    ]


async def cards(request: web.Request) -> web.Response:
    user = current_user(request)
    throttle(user["account_id"], "cards", CARDS_COOLDOWN)
    return web.json_response({"cards": await player_cards(request.app, user["username"])})


def finish_withdrawal(db: sqlite3.Connection, withdrawal_id: int, status: str, error: str | None = None, refund_to: str | None = None, amount: int = 0) -> bool:
    with tx(db):
        updated = db.execute(
            "UPDATE withdrawals SET status = ?, error = COALESCE(?, error) WHERE id = ? AND status IN ('pending', 'unknown')",
            (status, error, withdrawal_id),
        ).rowcount
        if updated and refund_to:
            db.execute("UPDATE users SET balance = balance + ? WHERE account_id = ?", (amount, refund_to))
    return bool(updated)


async def withdraw(request: web.Request) -> web.Response:
    user = current_user(request)
    data = await read_json(request)
    account_id = user["account_id"]
    db = request.app[db_key]
    balance = db.execute("SELECT balance FROM users WHERE account_id = ?", (account_id,)).fetchone()["balance"]
    amount = read_amount(data, "amount", WITHDRAW_MIN, max(balance, WITHDRAW_MIN), "Вывод")
    if amount > balance:
        raise ApiError("Недостаточно АР на балансе")
    throttle(account_id, "withdraw", WITHDRAW_COOLDOWN)
    card_number = str(data.get("card", ""))
    if card_number not in {card["number"] for card in await player_cards(request.app, user["username"])}:
        raise ApiError("Выберите свою карту из списка")
    bank = await bank_balance(request.app, force=True)
    if bank < amount:
        logger.error("В кассе не хватает АР на вывод %s для %s", amount, user["username"])
        notify(request.app, f"Не хватило АР на вывод: {user['username']} просит {amount} АР, на карте {bank} АР.")
        raise ApiError("Касса сейчас пуста, попробуйте позже или напишите администратору", 503)
    with tx(db):
        updated = db.execute(
            "UPDATE users SET balance = balance - ? WHERE account_id = ? AND balance >= ?",
            (amount, account_id, amount),
        ).rowcount
        if not updated:
            raise ApiError("Недостаточно АР на балансе")
        withdrawal_id = db.execute(
            "INSERT INTO withdrawals (account_id, amount, card_number, status, created_at) VALUES (?, ?, ?, 'pending', ?)",
            (account_id, amount, card_number, now()),
        ).lastrowid
    if DEV_MODE:
        finish_withdrawal(db, withdrawal_id, "done")
        return web.json_response({"ok": True, **await user_state(request.app, account_id)})
    try:
        await spw_request(
            request.app,
            "POST",
            "/transactions",
            {"receiver": card_number, "amount": amount, "comment": WITHDRAW_COMMENT},
        )
    except SpwError as error:
        invalidate_bank()
        if error.definitely_rejected:
            finish_withdrawal(db, withdrawal_id, "failed", f"rejected {error.upstream}", account_id, amount)
            raise ApiError("Перевод не прошёл, АР вернулись на баланс", 502)
        finish_withdrawal(db, withdrawal_id, "unknown", f"upstream {error.upstream}")
        logger.error("Вывод %s (%s АР, %s): SPWorlds ответил %s", withdrawal_id, amount, user["username"], error.upstream)
        notify(request.app, f"Вывод №{withdrawal_id} не подтвердился: {user['username']}, {amount} АР на карту {card_number}. Проверьте в админке.")
        raise ApiError("Перевод не подтвердился. Если АР не придут, напишите администратору", 502)
    except (aiohttp.ClientError, asyncio.TimeoutError) as error:
        invalidate_bank()
        finish_withdrawal(db, withdrawal_id, "unknown", repr(error))
        logger.error("Вывод %s (%s АР, %s) завис: %r", withdrawal_id, amount, user["username"], error)
        notify(request.app, f"Вывод №{withdrawal_id} не подтвердился: {user['username']}, {amount} АР на карту {card_number}. Проверьте в админке.")
        raise ApiError("Перевод не подтвердился. Если АР не придут, напишите администратору", 502)
    invalidate_bank()
    if not finish_withdrawal(db, withdrawal_id, "done"):
        logger.warning("Вывод %s прошёл, но статус уже изменён вручную", withdrawal_id)
    logger.info("Вывод %s: %s АР игроку %s на карту %s", withdrawal_id, amount, user["username"], card_number)
    notify(request.app, f"Вывод: {user['username']} получил {amount} АР на карту {card_number}.")
    return web.json_response({"ok": True, **await user_state(request.app, account_id)})


def period_stats(db: sqlite3.Connection, since: int) -> dict:
    row = db.execute(
        "SELECT COUNT(*) AS spins, COALESCE(SUM(bet), 0) AS bets, COALESCE(SUM(payout), 0) AS payouts FROM spins WHERE created_at >= ?",
        (since,),
    ).fetchone()
    deposited = db.execute(
        "SELECT COALESCE(SUM(paid_amount), 0) FROM deposits WHERE status = 'paid' AND paid_at >= ?", (since,)
    ).fetchone()[0]
    withdrawn = db.execute(
        "SELECT COALESCE(SUM(amount), 0) FROM withdrawals WHERE status = 'done' AND created_at >= ?", (since,)
    ).fetchone()[0]
    return {
        "spins": row["spins"],
        "bets": row["bets"],
        "payouts": row["payouts"],
        "profit": row["bets"] - row["payouts"],
        "deposited": deposited,
        "withdrawn": withdrawn,
    }


async def admin_stats(request: web.Request) -> web.Response:
    admin_user(request)
    db = request.app[db_key]
    try:
        bank = await bank_balance(request.app, force=True)
    except ApiError:
        bank = None
    owed = liabilities(db)
    problems = db.execute(
        """
        SELECT withdrawals.id, users.username, withdrawals.amount, withdrawals.card_number, withdrawals.status,
               withdrawals.error, withdrawals.created_at
        FROM withdrawals JOIN users ON users.account_id = withdrawals.account_id
        WHERE withdrawals.status = 'unknown' OR (withdrawals.status = 'pending' AND withdrawals.created_at < ?)
        ORDER BY withdrawals.id
        """,
        (now() - STUCK_AFTER,),
    ).fetchall()
    open_deposits = db.execute(
        """
        SELECT deposits.id, users.username, deposits.amount, deposits.status, deposits.created_at
        FROM deposits JOIN users ON users.account_id = deposits.account_id
        WHERE deposits.status IN ('pending', 'failed') AND deposits.created_at < ? AND deposits.created_at > ?
        ORDER BY deposits.created_at DESC LIMIT 30
        """,
        (now() - STUCK_AFTER, now() - 7 * 86400),
    ).fetchall()
    top = db.execute(
        """
        SELECT users.username, SUM(spins.payout - spins.bet) AS net, COUNT(*) AS spins
        FROM spins JOIN users ON users.account_id = spins.account_id
        WHERE spins.created_at >= ? GROUP BY spins.account_id ORDER BY net DESC LIMIT 5
        """,
        (now() - 86400,),
    ).fetchall()
    players = db.execute("SELECT COUNT(*) FROM users").fetchone()[0]
    return web.json_response(
        {
            "bank": bank,
            "owed": owed,
            "free": None if bank is None else bank - owed,
            "maxBetNow": None if bank is None else max_bet_for(bank - owed),
            "players": players,
            "rtp": sum(m * w for m, w in WHEEL) / WHEEL_TOTAL,
            "day": period_stats(db, now() - 86400),
            "total": period_stats(db, 0),
            "problems": [dict(row) for row in problems],
            "openDeposits": [dict(row) for row in open_deposits],
            "top": [dict(row) for row in top],
        }
    )


async def admin_withdrawal(request: web.Request) -> web.Response:
    admin = admin_user(request)
    data = await read_json(request)
    action = data.get("action")
    if action not in ("sent", "refund"):
        raise ApiError("Неизвестное действие")
    db = request.app[db_key]
    row = db.execute("SELECT * FROM withdrawals WHERE id = ?", (read_id(data),)).fetchone()
    if row is None or row["status"] not in ("pending", "unknown"):
        raise ApiError("Вывод не найден или уже разобран")
    if row["status"] == "pending" and row["created_at"] > now() - STUCK_AFTER:
        raise ApiError("Вывод ещё обрабатывается, подождите несколько минут")
    if action == "sent":
        done = finish_withdrawal(db, row["id"], "done", f"вручную: {admin['username']}")
    else:
        done = finish_withdrawal(db, row["id"], "refunded", f"вручную: {admin['username']}", row["account_id"], row["amount"])
    if not done:
        raise ApiError("Вывод уже разобран")
    invalidate_bank()
    logger.info("Админ %s разобрал вывод %s: %s", admin["username"], row["id"], action)
    return web.json_response({"ok": True})


async def admin_deposit(request: web.Request) -> web.Response:
    admin = admin_user(request)
    data = await read_json(request)
    deposit_id = data.get("id")
    if not isinstance(deposit_id, str):
        raise ApiError("Некорректный запрос")
    db = request.app[db_key]
    row = db.execute("SELECT * FROM deposits WHERE id = ?", (deposit_id,)).fetchone()
    if row is None or row["status"] not in ("pending", "failed"):
        raise ApiError("Счёт не найден или уже зачислен")
    if not credit_deposit(db, row["id"], row["account_id"], row["amount"], f"вручную: {admin['username']}"):
        raise ApiError("Счёт уже зачислен")
    invalidate_bank()
    logger.info("Админ %s вручную зачислил счёт %s на %s АР", admin["username"], row["id"], row["amount"])
    return web.json_response({"ok": True})


def recover_withdrawals(app: web.Application):
    db = app[db_key]
    rows = db.execute(
        """
        SELECT withdrawals.id, withdrawals.amount, withdrawals.card_number, users.username
        FROM withdrawals JOIN users ON users.account_id = withdrawals.account_id WHERE withdrawals.status = 'pending'
        """
    ).fetchall()
    for row in rows:
        finish_withdrawal(db, row["id"], "unknown", "перезапуск во время перевода")
        logger.error("Вывод %s остался незавершённым после перезапуска", row["id"])
        notify(app, f"Вывод №{row['id']} прервался перезапуском: {row['username']}, {row['amount']} АР на карту {row['card_number']}. Проверьте в админке.")


async def resources(app: web.Application):
    app[db_key] = open_db()
    app[http_key] = aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15))
    recover_withdrawals(app)
    yield
    await asyncio.gather(*background_tasks, return_exceptions=True)
    await app[http_key].close()
    app[db_key].close()


def create_app() -> web.Application:
    app = web.Application(middlewares=[error_middleware], client_max_size=64 * 1024)
    app.cleanup_ctx.append(resources)
    app.router.add_get("/", index)
    app.router.add_get("/media/{name}", media)
    app.router.add_get("/api/config", config)
    app.router.add_post("/api/auth", auth)
    app.router.add_post("/api/dev/login", dev_login)
    app.router.add_get("/api/me", me)
    app.router.add_get("/api/feed", feed)
    app.router.add_post("/api/spin", spin)
    app.router.add_post("/api/deposit", deposit)
    app.router.add_get("/api/deposit/{deposit_id}", deposit_status)
    app.router.add_post("/api/client-event", client_event)
    app.router.add_post("/api/webhook/payment", payment_webhook)
    app.router.add_get("/api/cards", cards)
    app.router.add_post("/api/withdraw", withdraw)
    app.router.add_get("/api/admin/stats", admin_stats)
    app.router.add_post("/api/admin/withdrawal", admin_withdrawal)
    app.router.add_post("/api/admin/deposit", admin_deposit)
    return app


async def main():
    if DEV_MODE and urlparse(PUBLIC_URL).hostname not in ("127.0.0.1", "localhost"):
        logger.error("DEV_MODE включён при боевом PUBLIC_URL, запуск отменён")
        raise SystemExit(1)
    if any(not isinstance(m, int) or m < 0 for m, _ in WHEEL):
        logger.error("В WHEEL допустимы только целые неотрицательные множители")
        raise SystemExit(1)
    rtp = sum(m * w for m, w in WHEEL) / WHEEL_TOTAL
    logger.info("Колесо: %s секторов, возврат игроку %.1f%%, наибольший множитель %s", len(WHEEL), rtp * 100, MAX_MULTIPLIER)
    if DEV_MODE:
        logger.warning("Включён DEV_MODE: деньги ненастоящие")
    if not CONFIGURED:
        logger.error("Не заполнены APP_ID, APP_TOKEN, CARD_ID или CARD_TOKEN: вход и оплата отключены")
    runner = web.AppRunner(create_app(), shutdown_timeout=20)
    await runner.setup()
    await web.TCPSite(runner, HOST, PORT).start()
    logger.info("Запущен на http://%s:%s", HOST, PORT)
    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGTERM, signal.SIGINT):
        try:
            loop.add_signal_handler(sig, stop.set)
        except NotImplementedError:
            pass
    try:
        await stop.wait()
        logger.info("Получен сигнал остановки, дожидаемся текущих запросов")
    finally:
        await runner.cleanup()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        logger.info("Ктрл+С")
    except Exception:
        logger.exception("Ошибка при выполнении скрипта")
        raise SystemExit(1) from None
