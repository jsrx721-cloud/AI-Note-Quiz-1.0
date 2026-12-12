# -*- coding: utf-8 -*-
"""
筆記視窗程式（雲端版：可部署成 Streamlit 網站，預設使用 Claude／OpenAI）

流程：匯入資料(txt/pdf/圖片OCR/錄音轉文字/網頁爬蟲) → 依標題切成區塊並保留來源位置（頁碼＋章節）
      → 生成筆記（有 Ollama：全文大綱 → 分節整理 → 全文總覽；沒有：離線摘要）
      → 由筆記出選擇題／非選題 → 作答並標記信心程度 → 依結果更新筆記的學習狀態（動態筆記）
      → 筆記可匯出成 Markdown／HTML（含表格排版）
"""
import base64
import glob
import hashlib
import hmac
import html as html_lib
import io
import ipaddress
import json
import os
import random
import re
import secrets as pysecrets
import shutil
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.error
import urllib.request
import uuid
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from html.parser import HTMLParser
from urllib.parse import urlparse

import streamlit as st


try:
    from PIL import Image, UnidentifiedImageError
except ImportError:
    Image = None

    class UnidentifiedImageError(Exception):
        pass
try:
    from PIL import ImageOps
except ImportError:
    ImageOps = None
try:
    import pytesseract
except ImportError:
    pytesseract = None
try:
    import pymupdf as fitz
except ImportError:
    try:
        import fitz
    except ImportError:
        fitz = None
try:
    from pypdf import PdfReader
except ImportError:
    PdfReader = None
try:
    import jieba
    jieba.setLogLevel(60)
except ImportError:
    jieba = None

MAX_FILE = 30 * 1024 * 1024
MAX_DOWNLOAD = 5 * 1024 * 1024
CHUNK_SIZE = 600
STATUS_COLORS = {"需加強": "#c62828", "待確認": "#e65100", "已掌握": "#2e7d32", "未練習": "#757575"}
STATUS_ORDER = ["需加強", "待確認", "未練習", "已掌握"]
CONF_TEXT = ["有把握", "略不確定", "非常不確定"]
QUIZ_TYPES = ["選擇題", "非選題", "混合出題"]

STOP_CH = set("的了是在和與及或也都就而為有不我你他這那以於之其並對將可能會要個中")
EN_STOP = {"the", "and", "for", "are", "with", "that", "this", "from", "was", "were", "have",
           "has", "can", "will", "not", "but", "you", "your", "its", "their", "which", "when"}

SCHEMA = """
CREATE TABLE IF NOT EXISTS courses(course_id INTEGER PRIMARY KEY, course_name TEXT UNIQUE NOT NULL, created_at TEXT);
CREATE TABLE IF NOT EXISTS sources(source_id INTEGER PRIMARY KEY, name TEXT, kind TEXT, added TEXT, course_id INTEGER);
CREATE TABLE IF NOT EXISTS chunks(chunk_id INTEGER PRIMARY KEY, source_id INTEGER, text TEXT, location TEXT);
CREATE TABLE IF NOT EXISTS notes(note_id INTEGER PRIMARY KEY, chunk_id INTEGER, heading TEXT,
                                 content TEXT, status TEXT DEFAULT '未練習', course_id INTEGER);
CREATE TABLE IF NOT EXISTS questions(question_id INTEGER PRIMARY KEY, note_id INTEGER, prompt TEXT,
                                     options TEXT, answer TEXT, explanation TEXT, course_id INTEGER);
CREATE TABLE IF NOT EXISTS attempts(attempt_id INTEGER PRIMARY KEY, question_id INTEGER, user_answer TEXT,
                                    correct INTEGER, confidence INTEGER, ts TEXT);
CREATE TABLE IF NOT EXISTS note_source_links(
    link_id INTEGER PRIMARY KEY, note_id INTEGER NOT NULL, chunk_id INTEGER NOT NULL,
    source_role TEXT DEFAULT 'support', created_at TEXT,
    UNIQUE(note_id, chunk_id));
CREATE INDEX IF NOT EXISTS idx_note_source_links_note ON note_source_links(note_id);
CREATE INDEX IF NOT EXISTS idx_note_source_links_chunk ON note_source_links(chunk_id);
CREATE TABLE IF NOT EXISTS review_schedule(
    note_id INTEGER PRIMARY KEY, due_at TEXT, interval_days REAL DEFAULT 0,
    repetitions INTEGER DEFAULT 0, ease_factor REAL DEFAULT 2.5, last_review TEXT);
CREATE TABLE IF NOT EXISTS wrong_answers(
    wrong_id INTEGER PRIMARY KEY, attempt_id INTEGER, question_id INTEGER, note_id INTEGER,
    user_answer TEXT, correct_answer TEXT, explanation TEXT, created_at TEXT);
CREATE TABLE IF NOT EXISTS translations(
    tkey TEXT PRIMARY KEY, target TEXT, text TEXT, created_at TEXT);
CREATE TABLE IF NOT EXISTS source_raw(source_id INTEGER PRIMARY KEY, raw_text TEXT);
"""


# ====================================================================== 文字處理
def is_cjk(s):
    return any("\u4e00" <= c <= "\u9fff" for c in s)


def split_sentences(text):
    parts = re.split(r"(?<=[。！？!?；;])|(?<=\w\.)\s+|\n+", text)
    return [p.strip() for p in parts if p and len(p.strip()) >= 4]


def extract_terms(text):
    out = []
    for w in re.findall(r"[A-Za-z][A-Za-z0-9_\-]{2,}", text):
        if w.lower() not in EN_STOP:
            out.append(w.lower())
    for run in re.findall(r"[\u4e00-\u9fff]+", text):
        if jieba is not None:
            cands = [t for t in jieba.lcut(run) if len(t) >= 2]
        else:
            cands = [run[i:i + n] for n in (2, 3, 4) for i in range(len(run) - n + 1)]
        out += [t for t in cands if t[0] not in STOP_CH and t[-1] not in STOP_CH]
    return out


def term_freq(texts):
    freq = Counter()
    for t in texts:
        freq.update(extract_terms(t))
    return freq


# 常用字（繁／簡）
COMMON_CJK = set(
    "的一是不了人我在有他這中大來上國個到說們為子和你地出道也時年得就那要下以生會自著去之過家學對可她裡後小麼心多天而能好都然沒日於起還發成事只作當想看文無開手十用主行方又如前所本見經頭面公同三已老從動兩長知民樣現分將外但身些與高意進把法此實回二理美點月明爾問力盡第條規定罪者應該並或及其別責任失故因果關係構成要件違刑訴訟權利義務效契約請求損害賠償主張證據判決院檢察官被告原處罰期間自由財產侵護目則例適準依照據情形況如必須得能包括含另外首先次最謂稱分屬關至從而進使造導致產存設立解除終止消滅取喪變內容式程序階段結影響條作功系統資料處析計算數訊網路設方問題答案重概念定義說明解釋範圍標基要般特相同間前後其中此外上以內而言來看認表示指提選擇採執行完開始束繼續持增加減少降低小少高低短新舊"
    "这个们为会时对发学国说过还种经现点问题与进实动机关于从来看没样当么应该开长无两体门东书见车头")
OCR_LANG = "chi_tra+eng"
OCR_WORD_MIN_CONF = 50        # 單一個字詞的信心度
OCR_MIN_KEEP_RATIO = 0.5      # 留下來的字詞要佔全部的一半以上
OCR_PAGE_MIN_CONF = 60        # 留下來的字詞平均信心度
OCR_MIN_CHARS = 8
OCR_MAX_SIDE = 3500           # 掃描頁轉成圖片的最長邊
HANDWRITING_HINT = ("手寫筆記請勾選「用 AI 視覺辨識」，並在側邊欄「AI 設定」填入 Claude 或 OpenAI 金鑰；"
                    "沒有 AI 時，Tesseract 只能可靠辨識印刷文字。")


def text_quality(text):
    """判斷擷取或 OCR 出來的文字是不是亂碼。回傳 (是否亂碼, 原因)，原因是給使用者看的中文說明。
    檢查：太短、無法顯示的字元、編碼錯誤的符號、非文字符號比例、字詞不通順（常用字比例）、
    英文單字沒有母音、每行只有一兩個字。"""
    t = re.sub(r"\s+", "", text or "")
    n = len(t)
    if n < 5:
        return True, "沒有辨識到足夠的文字"
    odd = len(re.findall(r"[\ue000-\uf8ff\ufffd\x00-\x08\x0b\x0c\x0e-\x1f]", t))
    if odd >= 3 or odd / n > 0.03:
        return True, "含有無法顯示的字元（常見於 PDF 字型編碼錯誤）"
    if len(re.findall(r"[\u0080-\u00ff]", t)) / n > 0.15:
        return True, "出現大量亂碼符號（疑似編碼錯誤）"

    def is_text(ch):
        if "\u4e00" <= ch <= "\u9fff" or ch.isascii() and ch.isalnum() or "\uff00" <= ch <= "\uffef":
            return True
        cat = unicodedata.category(ch)
        return cat[0] in ("P", "N") or cat == "Sm" or "\u3000" <= ch <= "\u303f"

    if sum(is_text(c) for c in t) / n < 0.70:
        return True, "含有大量不屬於文字的符號"
    cjk = re.findall(r"[\u4e00-\u9fff]", t)
    if len(cjk) >= 20 and sum(c in COMMON_CJK for c in cjk) / len(cjk) < 0.28:
        return True, "字詞不通順（疑似辨識錯誤）"
    words = re.findall(r"[A-Za-z]{3,}", text or "")
    if len(words) >= 8 and sum(1 for w in words if not re.search(r"[aeiouyAEIOUY]", w) and not w.isupper()) / len(words) > 0.4:
        return True, "英文單字不像正常單字（疑似辨識錯誤）"
    lines = [re.sub(r"\s+", "", ln) for ln in (text or "").splitlines() if ln.strip()]
    if len(lines) >= 8 and sum(1 for ln in lines if len(ln) <= 2) / len(lines) > 0.6:
        return True, "辨識結果很破碎（多數行只有一兩個字）"
    return False, ""


def looks_like_garbled(text):
    return text_quality(text)[0]


def clean_ocr_text(text):
    """整理 Tesseract 的輸出：中文字之間被塞進去的空白拿掉，只剩符號的行丟掉"""
    t = re.sub(r"(?<=[\u4e00-\u9fff\u3000-\u303f\uff00-\uffef])[ \t]+(?=[\u4e00-\u9fff\u3000-\u303f\uff00-\uffef])", "", text or "")
    keep = []
    for ln in t.splitlines():
        s = ln.strip()
        if not s or not re.search(r"[\u4e00-\u9fffA-Za-z0-9]", s):
            continue
        keep.append(re.sub(r"[ \t]{2,}", " ", s))
    return "\n".join(keep)


def preprocess_for_ocr(im):
    """灰階 + 自動對比；太小的圖放大（Tesseract 在字高約 30 像素時最準），太大的縮小"""
    g = ImageOps.autocontrast(ImageOps.grayscale(im), cutoff=1) if ImageOps is not None else im.convert("L")
    longest = max(g.size)
    if longest < 1800:
        k = 2400 / longest
        g = g.resize((int(g.width * k), int(g.height * k)), Image.LANCZOS)
    elif longest > 4000:
        g.thumbnail((4000, 4000))
    return g


def _ocr_words(data, min_conf):
    """把 image_to_data 的結果依「區塊／段落／行」組回文字，只保留信心度夠高的字詞"""
    lines, all_conf, kept_conf = {}, [], []
    for i, raw in enumerate(data.get("text", [])):
        txt = (raw or "").strip()
        try:
            conf = float(data["conf"][i])
        except (ValueError, KeyError, IndexError):
            continue
        if not txt or conf < 0:
            continue
        all_conf.append(conf)
        if conf < min_conf:
            continue
        kept_conf.append(conf)
        lines.setdefault((data["block_num"][i], data["par_num"][i], data["line_num"][i]), []).append(txt)
    return "\n".join(" ".join(ws) for _, ws in sorted(lines.items())), all_conf, kept_conf


def ocr_image_checked(im, lang=OCR_LANG):
    """用 Tesseract 辨識一張圖，並把關品質。回傳 (文字, 原因)：
    文字是空字串，代表這張圖無法可靠辨識（多半是手寫字或畫質太差），原因會說明為什麼。
    這樣就不會把亂碼寫進筆記。"""
    if pytesseract is None or Image is None:
        raise ValueError("圖片／掃描頁的 OCR 需要 pillow、pytesseract 與 Tesseract-OCR。\n" + HANDWRITING_HINT)
    gray = preprocess_for_ocr(im)
    try:
        data = pytesseract.image_to_data(gray, lang=lang, config="--oem 1 --psm 3",
                                         output_type=pytesseract.Output.DICT)
    except pytesseract.TesseractError as e:
        raise ValueError("Tesseract 缺少繁體中文語言包（chi_tra），請重新安裝並勾選 Chinese - Traditional。\n"
                         + HANDWRITING_HINT) from e
    raw, all_conf, kept_conf = _ocr_words(data, OCR_WORD_MIN_CONF)
    if not all_conf:
        return "", "沒有辨識到任何文字"
    text = clean_ocr_text(raw)
    if len(re.sub(r"\s+", "", text)) < OCR_MIN_CHARS:
        return "", "可信的文字太少"
    ratio, mean = len(kept_conf) / len(all_conf), sum(kept_conf) / len(kept_conf)
    if ratio < OCR_MIN_KEEP_RATIO or mean < OCR_PAGE_MIN_CONF:
        return "", f"辨識信心度太低（保留 {ratio:.0%}、平均 {mean:.0f}），多半是手寫字或畫質不佳"
    bad, why = text_quality(text)
    if bad:
        return "", why
    return text, ""


def fmt_pages(pages):
    """[3,4,5,9] → 『第 3–5、9 頁』"""
    pages, parts, i = sorted(pages), [], 0
    while i < len(pages):
        j = i
        while j + 1 < len(pages) and pages[j + 1] == pages[j] + 1:
            j += 1
        parts.append(str(pages[i]) if i == j else f"{pages[i]}–{pages[j]}")
        i = j + 1
    return "第 " + "、".join(parts) + " 頁"



# ====================================================================== 結構化切塊（依標題）
HEAD_L1 = re.compile(r"^(?:[壹貳參肆伍陸柒捌玖拾]+[、．.]|第[一二三四五六七八九十百0-9]+[章編篇])")
HEAD_L2 = re.compile(r"^(?:[一二三四五六七八九十]+[、．.]|第[一二三四五六七八九十百0-9]+節)")
HEAD_L3 = re.compile(r"^(?:\d{1,2}[、．.)]|[（(][一二三四五六七八九十0-9]+[）)])")
HEAD_MD = re.compile(r"^(#{1,6})\s+(\S.*)$")

# 內建英文文獻／論文標題規則（層級 1～3）
HEAD_EN_L1 = re.compile(
    r"^(?:(?:Section|Chapter|Part|Article)\s+[IVX0-9A-Z]+[.:]?\s+\S.*|"
    r"(?:\d{1,2}[.)]\s+|[IVX]{1,6}[.)]\s+)[A-Z][^.!?]{1,90}|"
    r"(?:Abstract|Introduction|Background|Literature Review|Related Work|"
    r"Method(?:s|ology)?|Materials and Methods|Experimental Setup|"
    r"Results?|Findings|Discussion|Analysis|Implications|Limitations|"
    r"Conclusion(?:s)?|Summary|Future Work|References|Bibliography|Appendix(?:\s+[A-Z0-9]+)?))$",
    re.I
)
HEAD_EN_L2 = re.compile(r"^(?:\d{1,2}\.\d{1,2}[.)]?\s+|[A-Z][.)]\s+)[A-Za-z][^.!?]{1,90}$")
HEAD_EN_L3 = re.compile(r"^(?:\d{1,2}\.\d{1,2}\.\d{1,2}[.)]?\s+|\([a-z0-9]{1,3}\)\s+)[A-Za-z][^.!?]{1,90}$")

HEAD_MAX_ZH = 30
HEAD_MAX_EN = 90
PATH_SEP = " › "
LOC_SEP = "｜"
OVERVIEW_TAG = "【總覽】"


def heading_level(line):
    """自動判斷中英文標題層級（1~3），英文上限 90 字元、中文上限 30 字元。"""
    s = line.strip()
    if not s:
        return 0, ""
    m = HEAD_MD.match(s)
    if m:
        return min(len(m.group(1)), 3), m.group(2).strip()[:50]
    if s[-1] in "。！？!?；;，," or "。" in s or "→" in s or len(s) > 100:
        return 0, ""
    core = re.sub(r"[（(][^）)]*[）)]", "", s)
    max_len = HEAD_MAX_ZH if is_cjk(core) else HEAD_MAX_EN
    if len(core) > max_len or ("，" in core and len(core) > 24):
        return 0, ""

    if HEAD_EN_L3.match(s):
        return 3, s[:60]
    if HEAD_EN_L2.match(s):
        return 2, s[:60]
    if HEAD_EN_L1.match(s):
        return 1, s[:60]

    for lv, rx in ((1, HEAD_L1), (2, HEAD_L2), (3, HEAD_L3)):
        if rx.match(s):
            return lv, s
    return 0, ""


def noise_lines(blocks):
    cnt = Counter()
    for text, _ in blocks:
        cnt.update({x.strip() for x in text.splitlines() if x.strip()})
    need = max(3, int(len(blocks) * 0.6))
    return {l for l, c in cnt.items() if c >= need and len(l) <= 40}


def split_sections(blocks):
    stack, out = [], []
    cur = {"lines": [], "loc": None, "path": ""}
    noise = noise_lines(blocks)

    def flush():
        if "".join(cur["lines"]).strip():
            out.append((cur["path"], "\n".join(cur["lines"]), cur["loc"]))
        cur["lines"], cur["loc"] = [], None

    for text, loc in blocks:
        for line in text.splitlines():
            if line.strip() in noise or re.fullmatch(r"\s*\d{1,4}\s*", line):
                continue
            lv, title = heading_level(line)
            if lv:
                flush()
                stack[:] = [x for x in stack if x[0] < lv]
                stack.append((lv, title[:50]))
                cur["path"] = PATH_SEP.join(t for _, t in stack)
            elif line.strip():
                if cur["loc"] is None:
                    cur["loc"] = loc
                cur["lines"].append(line.strip())
        flush()
    return out


def make_chunks(blocks, size=CHUNK_SIZE):
    merged = []
    for path, text, loc in split_sections(blocks):
        if merged:
            p = merged[-1]
            if (p[0] == path or len(p[1]) < 40) and len(p[1]) + len(text) <= size * 1.3:
                p[0], p[1], p[3] = path, p[1] + "\n" + text, loc
                continue
        merged.append([path, text, loc, loc])
    chunks = []
    for path, text, loc1, loc2 in merged:
        loc = loc1 if loc1 == loc2 else f"{loc1}～{loc2}"
        parts, group, length = [], [], 0
        for s in split_sentences(text):
            group.append(s)
            length += len(s)
            if length >= size:
                parts.append(group)
                group, length = [], 0
        if group:
            parts.append(group)
        if len(parts) > 1 and sum(len(x) for x in parts[-1]) < size // 3:
            parts[-2].extend(parts.pop())
        for k, g in enumerate(parts, 1):
            joined = ("" if is_cjk("".join(g)) else " ").join(g).strip()
            if len(joined) < (10 if path else 20):
                continue
            where = loc if len(parts) == 1 else f"{loc}（第{k}段）"
            chunks.append((joined, where + (LOC_SEP + path if path else "")))
    return chunks


def section_of(location, depth=1):
    if LOC_SEP not in location:
        return ""
    return PATH_SEP.join(location.split(LOC_SEP, 1)[1].split(PATH_SEP)[:depth])


def build_outline(locations, limit=60):
    seen, lines = set(), []
    for loc in locations:
        if LOC_SEP not in loc:
            continue
        parts = loc.split(LOC_SEP, 1)[1].split(PATH_SEP)
        for d in range(1, len(parts) + 1):
            key = tuple(parts[:d])
            if key not in seen:
                seen.add(key)
                lines.append("  " * (d - 1) + parts[d - 1])
    if len(lines) > limit:
        lines = lines[:limit] + ["…"]
    return "\n".join(lines)


def strip_md(text):
    out = []
    for line in text.splitlines():
        s = line.strip()
        if not s or s.startswith(("|", ">")):
            continue
        s = re.sub(r"^#{1,6}\s*", "", s)
        s = re.sub(r"^[-*•]\s+", "", s)
        s = re.sub(r"^\d+[.)]\s+", "", s)
        s = s.replace("**", "").replace("`", "").strip()
        if not s or s.startswith("關鍵詞"):
            continue
        out.append(s)
    return "\n".join(out)


def summarize(text, freq, title=None):
    sents = split_sentences(text)
    if not sents:
        return None
    scored = []
    for i, s in enumerate(sents):
        sc = sum(freq[t] for t in set(extract_terms(s))) / (len(s) ** 0.5 + 1)
        scored.append((sc, i))
    k = 3 if len(text) >= 400 else 2
    top = sorted(sorted(scored, reverse=True)[:k], key=lambda x: x[1])
    picked = [sents[i] for _, i in top]
    ranked = sorted(set(extract_terms(text)), key=lambda t: (-freq[t] * len(t), -len(t), t))
    keys = []
    for t in ranked:
        if any(t in x or x in t for x in keys):
            continue
        keys.append(t)
        if len(keys) >= 5:
            break
    content = "\n".join("- " + s for s in picked)
    if keys:
        content += "\n\n**關鍵詞**：" + "、".join(keys)
    heading = (title or (keys[0] if keys else sents[0][:12]))[:30]
    return heading, content


OLLAMA_URL = os.environ.get("OLLAMA_URL", "http://localhost:11434")


def ollama_request(path, payload=None, timeout=300):
    data = json.dumps(payload, ensure_ascii=False).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(OLLAMA_URL + path, data=data, headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        try:
            detail = json.loads(e.read().decode("utf-8")).get("error", "")
        except Exception:
            detail = ""
        if "memory" in detail.lower():
            raise RuntimeError("電腦的記憶體不足，載不起這個模型。請改用較小的模型，例如 qwen3-vl:2b"
                               "（先執行 ollama pull qwen3-vl:2b），並關閉其他佔用記憶體的程式。\n"
                               f"（原始訊息：{detail}）") from e
        if e.code == 404:
            raise RuntimeError("Ollama 找不到這個模型。請在命令列執行：ollama pull 模型名稱，"
                               "或按「測試 Ollama」查看已安裝的模型。" + (f"\n（{detail}）" if detail else "")) from e
        raise RuntimeError(f"Ollama 回應錯誤（HTTP {e.code}）：{detail or e.reason}") from e
    except urllib.error.URLError as e:
        raise RuntimeError("連不上 Ollama（http://localhost:11434）。請確認 Ollama 已經啟動"
                           "（工作列有羊駝圖示，或在命令列執行 ollama serve）。") from e
    except (socket.timeout, TimeoutError) as e:
        raise RuntimeError("Ollama 回應逾時。模型第一次載入或電腦效能較慢時可能發生，"
                           "請稍後再試，或改用較小的模型。") from e
    except json.JSONDecodeError as e:
        raise RuntimeError("Ollama 回傳的資料格式不正確。") from e


def ollama_models():
    data = ollama_request("/api/tags", timeout=5)
    return [m.get("name", "") for m in data.get("models", []) if m.get("name")]


def model_installed(model, installed):
    names = {n if ":" in n else n + ":latest" for n in installed}
    return (model if ":" in model else model + ":latest") in names


def _clean_reply(reply):
    reply = re.sub(r"<think>.*?</think>", "", reply or "", flags=re.S).strip()
    reply = re.sub(r"^```(?:markdown|md)?\s*\n", "", reply)
    reply = re.sub(r"\n```\s*$", "", reply)
    return reply.strip()


def ollama_generate(prompt, model, timeout=600):
    data = ollama_request("/api/generate", {"model": model, "prompt": prompt, "stream": False,
                                            "options": {"temperature": 0.2, "num_ctx": 8192}}, timeout=timeout)
    if data.get("error"):
        raise RuntimeError(f"Ollama 回報錯誤：{data['error']}")
    return _clean_reply(data.get("response"))


def ai_note(text, doc="", path="", outline=""):
    prompt = (
        "你是大學生的複習筆記助手。請把「這一段原文」整理成結構化的複習筆記，使用繁體中文。\n"
        "若原文是英文，仍以繁體中文整理，專有名詞第一次出現時在中文後面用括號附英文原文（例如「梯度下降（gradient descent）」）。\n"
        f"資料名稱：{doc or '（未命名）'}\n"
        f"這一段所在的章節：{path or '（無章節資訊）'}\n"
        + (f"整份資料的大綱（只用來了解這一段在全文中的位置，不要整理大綱本身）：\n{outline}\n" if outline else "")
        + "\n輸出格式（第一行固定寫標題，其餘用 Markdown）：\n"
          "標題：不超過14字\n"
          "- 條列重點（3～6點；保留條號、數字、年份、人名、案例）\n"
          "- 有定義或條文時，用「**名詞或條號**：內容」\n"
          "**關鍵詞**：詞一、詞二、詞三\n"
          "若原文有兩個以上的對象在比較，或有「要件／效果／例外」這類並列項目，請改用 Markdown 表格呈現。\n"
          "規則：只能依據原文整理，不可加入原文沒有的資訊；不要寫前言或結語；不要整段照抄原文。\n\n"
          "=== 原文 ===\n" + text)
    reply = llm_text(prompt)
    lines = [l.rstrip() for l in reply.splitlines()]
    while lines and not lines[0].strip():
        lines.pop(0)
    if len(lines) < 2:
        return None
    m = re.match(r"^[#*\s]*標題\s*[：:]\s*(.+)$", lines[0].strip())
    heading = (m.group(1) if m else lines[0]).strip().strip("#*：:  ")[:24]
    content = "\n".join(lines[1:]).strip()
    if not heading or len(content) < 10:
        return None
    return heading, content


def ai_overview(doc, outline, items):
    digest = []
    for path, h, c in items:
        digest.append(f"- 〔{path or '全文'}〕{h}：{strip_md(c).replace(chr(10), ' ')[:140]}")
    prompt = (
        "你是大學生的複習筆記助手。以下是同一份資料「各段筆記」的重點，請寫出整份資料的『總覽』，"
        "使用繁體中文與 Markdown，只依據提供的內容，不要加入沒有的資訊，不要寫前言或結語：\n"
        "## 內容架構（用條列呈現各章節之間的邏輯關係）\n"
        "## 核心概念（5～8個，每個一句話）\n"
        "## 複習提醒（容易混淆或需要背誦的地方）\n\n"
        f"資料名稱：{doc}\n"
        + (f"大綱：\n{outline}\n\n" if outline else "\n")
        + "各段筆記：\n" + "\n".join(digest)[:6000])
    reply = llm_text(prompt)
    if len(reply) < 30:
        return None
    return OVERVIEW_TAG + doc[:30], reply


# ====================================================================== 雲端 AI 層（Claude／OpenAI／Ollama）
class AIError(RuntimeError):
    pass


class AIAuthError(AIError):
    pass


class AICapError(AIError):
    pass


_TLS = threading.local()
_AI_LOCK = threading.Lock()
PROVIDERS = {"claude": "Claude（Anthropic）", "openai": "OpenAI", "ollama": "Ollama（本機，只能在自己的電腦用）"}
STT_PROVIDERS = {"openai": "OpenAI 雲端語音轉文字（建議）", "local": "本機 faster-whisper（只能在自己的電腦用）"}
# 模型名稱會隨時間更新，網站側邊欄可以直接改，不必改程式
DEFAULT_MODELS = {"claude": "claude-sonnet-5-5", "openai": "gpt-5.6-terra", "ollama": "qwen3:4b"}
DEFAULT_OLLAMA_VISION = "qwen3-vl:4b"
DEFAULT_STT_MODEL = "whisper-1"
DEFAULT_AI_CAP = 300
ANTHROPIC_URL = "https://api.anthropic.com/v1/messages"
OPENAI_URL = "https://api.openai.com/v1"
OPENAI_AUDIO_LIMIT = 24 * 1024 * 1024
AUDIO_SEGMENT_SEC = 900

VISION_PROMPT = (
    "請逐字辨識並轉錄這張課堂筆記圖片中的所有可辨識文字（包含手寫字與 PDF 掃描／手寫內容）。"
    "請使用繁體中文，保留原本的標題、段落、條列與公式順序。"
    "不要摘要、不要改寫、不要自行補充圖片中沒有的內容。"
    "看不清楚的字請標記為「[不確定]」，不要猜測。"
    "只輸出轉錄文字，不要加上前言或說明。"
)


def _secret(name):
    """先看 Streamlit secrets，再看環境變數；都沒有就回傳空字串"""
    try:
        v = st.secrets.get(name)
    except Exception:
        v = None
    if v is None or str(v).strip() == "":
        v = os.environ.get(name, "")
    return str(v).strip()


def owner_key(provider):
    names = {"claude": ("ANTHROPIC_API_KEY", "CLAUDE_API_KEY"), "openai": ("OPENAI_API_KEY",)}.get(provider, ())
    for n in names:
        v = _secret(n)
        if v:
            return v
    return ""


def current_cfg():
    """把目前的 AI 設定打包成一般 dict（可以安全地交給背景執行緒使用）"""
    ss = st.session_state
    keys = {}
    for p, ukey in (("claude", "user_claude_key"), ("openai", "user_openai_key")):
        mine = (ss.get(ukey) or "").strip()
        if mine:
            keys[p] = (mine, False)               # 使用者自己的金鑰：不受次數上限
        else:
            ok = owner_key(p)
            keys[p] = (ok, bool(ok))              # 站長的金鑰：有次數上限
    provider = ss.get("ai_provider")
    if provider not in PROVIDERS:
        provider = "claude" if keys["claude"][0] else ("openai" if keys["openai"][0] else "claude")
    try:
        cap = int(_secret("MAX_AI_CALLS") or DEFAULT_AI_CAP)
    except ValueError:
        cap = DEFAULT_AI_CAP
    return {
        "provider": provider,
        "claude_model": (ss.get("claude_model") or DEFAULT_MODELS["claude"]).strip(),
        "openai_model": (ss.get("openai_model") or DEFAULT_MODELS["openai"]).strip(),
        "ollama_model": (ss.get("ollama_model") or DEFAULT_MODELS["ollama"]).strip(),
        "ollama_vision": (ss.get("ollama_vision") or DEFAULT_OLLAMA_VISION).strip(),
        "stt": ss.get("stt_provider") if ss.get("stt_provider") in STT_PROVIDERS else "openai",
        "stt_model": (ss.get("stt_model") or DEFAULT_STT_MODEL).strip(),
        "keys": keys,
        "cap": cap,
        "counter": ss.setdefault("_ai_counter", {"n": 0}),
    }


def get_cfg():
    return getattr(_TLS, "cfg", None) or current_cfg()


class use_cfg:
    """在背景執行緒裡沿用主執行緒的 AI 設定"""

    def __init__(self, cfg):
        self.cfg = cfg

    def __enter__(self):
        _TLS.cfg = self.cfg

    def __exit__(self, *exc):
        _TLS.cfg = None


def provider_ready(cfg, provider=None):
    p = provider or cfg["provider"]
    return True if p == "ollama" else bool(cfg["keys"][p][0])


def _count_call(cfg, provider):
    """使用站長金鑰時才計次，避免被陌生人把額度用光"""
    if provider == "ollama" or not cfg["keys"][provider][1]:
        return
    with _AI_LOCK:
        if cfg["counter"]["n"] >= cfg["cap"]:
            raise AICapError(f"這次連線使用站長金鑰的 AI 次數已達上限（{cfg['cap']} 次）。"
                             "請在側邊欄填入你自己的 API 金鑰後繼續，或重新整理網頁。")
        cfg["counter"]["n"] += 1


def _err_detail(e):
    try:
        raw = e.read().decode("utf-8", errors="replace")
        data = json.loads(raw)
        err = data.get("error", data)
        if isinstance(err, dict):
            return str(err.get("message") or err)[:400]
        return str(err)[:400]
    except Exception:
        return ""


def _http_post(url, headers, body, timeout=240, retries=3):
    last = None
    for attempt in range(retries + 1):
        req = urllib.request.Request(url, data=body, headers=headers, method="POST")
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            detail = _err_detail(e)
            low = detail.lower()
            transient = e.code in (429, 500, 502, 503, 504, 529) and not any(
                w in low for w in ("quota", "credit", "billing", "insufficient"))
            if transient and attempt < retries:
                time.sleep(2 ** attempt * 2)
                continue
            if e.code in (401, 403):
                raise AIAuthError(f"API 金鑰無效或沒有權限（HTTP {e.code}）。{detail}") from e
            if e.code == 404:
                raise AIError(f"找不到這個模型或網址（HTTP 404）。請到側邊欄「AI 設定」確認模型名稱。{detail}") from e
            if e.code == 429:
                raise AIError(f"AI 額度不足或請求太頻繁（HTTP 429）。{detail}") from e
            raise AIError(f"AI 服務回應錯誤（HTTP {e.code}）：{detail or e.reason}") from e
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
            last = e
            if attempt < retries:
                time.sleep(2 ** attempt)
                continue
    raise AIError(f"連不上 AI 服務，請稍後再試。（{last}）")


def prepare_image(image_bytes, max_side=2000):
    """縮圖並轉成 JPEG，降低上傳大小與費用；沒有 Pillow 就原樣送出 PNG"""
    if Image is None:
        return image_bytes, "image/png"
    try:
        with Image.open(io.BytesIO(image_bytes)) as im:
            im.load()
            im = im.convert("RGB")
            im.thumbnail((max_side, max_side))
            buf = io.BytesIO()
            im.save(buf, format="JPEG", quality=88)
            return buf.getvalue(), "image/jpeg"
    except Exception:
        return image_bytes, "image/png"


def _claude_call(cfg, prompt, image, max_tokens):
    key = cfg["keys"]["claude"][0]
    if not key:
        raise AIAuthError("尚未設定 Claude API 金鑰。請在側邊欄「AI 設定」填入，或改用 OpenAI。")
    content = []
    if image:
        data, mime = image
        content.append({"type": "image", "source": {"type": "base64", "media_type": mime,
                                                    "data": base64.b64encode(data).decode("ascii")}})
    content.append({"type": "text", "text": prompt})
    payload = {"model": cfg["claude_model"], "max_tokens": int(max_tokens),
               "messages": [{"role": "user", "content": content}]}
    _count_call(cfg, "claude")
    data = _http_post(ANTHROPIC_URL,
                      {"x-api-key": key, "anthropic-version": "2023-06-01", "content-type": "application/json"},
                      json.dumps(payload, ensure_ascii=False).encode("utf-8"))
    return "".join(b.get("text", "") for b in data.get("content", []) if b.get("type") == "text")


def _openai_call(cfg, prompt, image, max_tokens):
    key = cfg["keys"]["openai"][0]
    if not key:
        raise AIAuthError("尚未設定 OpenAI API 金鑰。請在側邊欄「AI 設定」填入，或改用 Claude。")
    if image:
        data, mime = image
        content = [{"type": "text", "text": prompt},
                   {"type": "image_url", "image_url": {"url": f"data:{mime};base64,{base64.b64encode(data).decode('ascii')}"}}]
    else:
        content = prompt
    payload = {"model": cfg["openai_model"], "messages": [{"role": "user", "content": content}],
               "max_completion_tokens": max(int(max_tokens) * 2, 2000)}
    _count_call(cfg, "openai")
    data = _http_post(OPENAI_URL + "/chat/completions",
                      {"Authorization": "Bearer " + key, "Content-Type": "application/json"},
                      json.dumps(payload, ensure_ascii=False).encode("utf-8"))
    try:
        return data["choices"][0]["message"].get("content") or ""
    except (KeyError, IndexError, TypeError) as e:
        raise AIError("OpenAI 回傳的格式不正確。") from e


def llm_text(prompt, max_tokens=4096):
    """純文字生成：依設定走 Claude／OpenAI／Ollama"""
    cfg = get_cfg()
    p = cfg["provider"]
    if p == "claude":
        return _clean_reply(_claude_call(cfg, prompt, None, max_tokens))
    if p == "openai":
        return _clean_reply(_openai_call(cfg, prompt, None, max_tokens))
    return ollama_generate(prompt, cfg["ollama_model"])


def llm_vision(image_bytes, prompt, max_tokens=4096):
    cfg = get_cfg()
    p = cfg["provider"]
    img = prepare_image(image_bytes)
    if p == "claude":
        return _clean_reply(_claude_call(cfg, prompt, img, max_tokens))
    if p == "openai":
        return _clean_reply(_openai_call(cfg, prompt, img, max_tokens))
    return ollama_vision_transcribe(image_bytes, cfg["ollama_vision"], prompt)


def vision_transcribe(image_bytes):
    """手寫字／掃描頁／圖片 → 文字（預設雲端 AI）"""
    cfg = get_cfg()
    if cfg["provider"] == "ollama":
        return ollama_vision_transcribe(image_bytes, cfg["ollama_vision"])
    text = llm_vision(image_bytes, VISION_PROMPT)
    if not text.strip():
        raise ValueError("AI 沒有回傳辨識文字，請換一張較清楚的圖片。")
    return text


def parallel_map(fn, items, workers=4, progress=None):
    """用多個執行緒同時呼叫 AI。回傳 [(成功與否, 結果或例外), ...]，順序與 items 相同。"""
    cfg = get_cfg()
    if cfg["provider"] == "ollama":
        workers = 1

    def run(i):
        with use_cfg(cfg):
            try:
                return i, True, fn(items[i])
            except Exception as e:
                return i, False, e

    results = [None] * len(items)
    if not items:
        return results
    done = 0
    with ThreadPoolExecutor(max_workers=max(1, workers)) as ex:
        futs = [ex.submit(run, i) for i in range(len(items))]
        for f in as_completed(futs):
            i, ok, v = f.result()
            results[i] = (ok, v)
            done += 1
            if progress:
                progress(done, len(items))
    return results


# ---------------------------------------------------------------------- 分段批次處理（修正逐字稿、翻譯）
SEG_RE = re.compile(r"^@@(\d+)@@[ \t]*$", re.M)
ONLY_RESULT = "（只輸出結果本身，不要加前言、說明或標記。）"


def _pack_batches(texts, max_chars):
    batches, cur, n = [], [], 0
    for i, t in enumerate(texts):
        if cur and n + len(t) > max_chars:
            batches.append(cur)
            cur, n = [], 0
        cur.append(i)
        n += len(t)
    if cur:
        batches.append(cur)
    return batches


def _parse_segments(reply, n):
    parts = SEG_RE.split(reply or "")
    got = {}
    for k in range(1, len(parts) - 1, 2):
        got[int(parts[k])] = parts[k + 1].strip()
    if set(got) != set(range(1, n + 1)):
        return None
    return [got[j] for j in range(1, n + 1)]


def ai_map_segments(texts, instruction, max_chars=3000, progress=None):
    """把多段文字分批送給 AI 處理。回傳 (結果清單, 錯誤訊息清單)；失敗的段落結果是 None。"""
    results = [None] * len(texts)
    batches = _pack_batches(texts, max_chars)

    def tokens(idxs):
        return min(16000, int(sum(len(texts[i]) for i in idxs) * 2) + 800)

    def single(i):
        return llm_text(instruction + "\n\n" + ONLY_RESULT + "\n\n" + texts[i], tokens([i])).strip()

    def run(batch):
        if len(batch) == 1:
            return [single(batch[0])]
        body = "\n\n".join(f"@@{k}@@\n{texts[i]}" for k, i in enumerate(batch, 1))
        reply = llm_text(instruction + f"\n\n共 {len(batch)} 段，每段以單獨一行的「@@編號@@」開頭。"
                         "請依序輸出，並原樣保留每一個「@@編號@@」標記行。\n\n" + body, tokens(batch))
        parsed = _parse_segments(reply, len(batch))
        return parsed if parsed is not None else [single(i) for i in batch]

    outs = parallel_map(run, batches, progress=progress)
    errors = []
    for batch, (ok, v) in zip(batches, outs):
        if ok:
            for i, t in zip(batch, v):
                results[i] = t or None
        else:
            msg = str(v)
            if msg not in errors:
                errors.append(msg)
    return results, errors


def ai_correct_blocks(blocks, hint="", progress=None):
    """修正語音轉文字的錯字、同音字、專有名詞與簡繁。回傳 (新的 blocks, 錯誤清單)。
    只做修正，不摘要；AI 回傳長度差太多的段落會被丟棄、沿用原文。"""
    inst = ("你是課堂錄音逐字稿的校對員。下面是語音辨識（可能有同音錯字、斷句錯誤、簡體字）產生的逐字稿。"
            "請修正：1. 同音或近音的錯字　2. 專有名詞與術語"
            + (f"（科目或名詞提示：{hint}）" if hint.strip() else "")
            + "　3. 標點與斷句　4. 簡體字改為繁體中文。\n"
            "規則：不可摘要、不可刪減或新增內容、不可改變語意與口語語氣；沒把握的字詞保持原樣。")
    texts = [b[0] for b in blocks]
    outs, errors = ai_map_segments(texts, inst, 3000, progress)
    fixed = []
    for (orig, loc), new in zip(blocks, outs):
        ok = new and 0.6 <= len(new) / max(1, len(orig)) <= 1.5
        fixed.append((new if ok else orig, loc))
    return fixed, errors


# ---------------------------------------------------------------------- 翻譯
def is_english(text):
    t = text or ""
    letters = len(re.findall(r"[A-Za-z]", t))
    cjk = len(re.findall(r"[一-鿿]", t))
    return letters >= 30 and letters > cjk * 3


TRANSLATE_TARGETS = {
    "繁體中文": ("你是專業的學術翻譯。請把以下內容翻譯成繁體中文（台灣用語）。"
              "規則：忠實翻譯，不摘要、不省略、不加評論；保留 Markdown 格式、表格、條列、數字與公式；"
              "專有名詞第一次出現時，在中文後面用括號附上英文原文（例如「梯度下降（gradient descent）」）；"
              "人名與程式碼維持原樣。"),
    "English": ("You are a professional academic translator. Translate the following text into clear, "
                "natural English. Be faithful: do not summarize, omit or add commentary. Keep Markdown, "
                "tables, lists, numbers and formulas unchanged."),
}


def _tkey(target, text):
    return hashlib.sha1((target + "\n" + text).encode("utf-8")).hexdigest()


def translate_texts(store, texts, target="繁體中文", progress=None):
    """翻譯多段文字，結果快取在資料庫（同一段不會重複花錢）。回傳 (譯文清單, 錯誤清單)"""
    keys = [_tkey(target, t) for t in texts]
    cached = store.get_translations(keys)
    out = [cached.get(k) for k in keys]
    todo = [i for i, v in enumerate(out) if v is None and texts[i].strip()]
    errors = []
    if todo:
        res, errors = ai_map_segments([texts[i] for i in todo], TRANSLATE_TARGETS[target], 3000, progress)
        rows = []
        for i, r in zip(todo, res):
            if r:
                out[i] = r
                rows.append((keys[i], target, r))
        store.put_translations(rows)
    return out, errors


# ---------------------------------------------------------------------- AI 出題
def _extract_json(text):
    t = (text or "").strip()
    i, j = t.find("{"), t.rfind("}")
    if i < 0 or j <= i:
        return None
    try:
        data = json.loads(t[i:j + 1])
    except ValueError:
        return None
    return data if isinstance(data, dict) else None


def ai_make_question(heading, content, desired, src_text=""):
    """請 AI 依筆記出一題。格式不合就回傳 None（呼叫端會改用離線規則出題）。"""
    material = f"筆記標題：{heading}\n筆記內容：\n{content[:2500]}"
    if src_text:
        material += f"\n\n對應原文（供查證）：\n{src_text[:1500]}"
    common = ("只能使用下方資料中有的資訊，不可編造；題目要能獨立閱讀，不要出現「筆記」「上文」「根據資料」等字眼；"
              "使用與資料相同的語言（資料是中文就用繁體中文）。只輸出 JSON，不要其他文字或程式碼框。\n\n")
    if desired == "選擇題":
        prompt = ("你是大學考試的命題老師。請根據資料出 1 題四選一的選擇題，測驗一個重要概念。\n" + common +
                  '格式：{"prompt":"題目","options":["選項1","選項2","選項3","選項4"],'
                  '"answer":"必須與其中一個選項文字完全相同","explanation":"為什麼這個答案正確，並點出常見誤解"}\n'
                  "選項要互斥且長度相近，錯誤選項要似是而非，不可使用「以上皆是／皆非」。\n\n" + material)
    else:
        prompt = ("你是大學考試的命題老師。請根據資料出 1 題簡答／申論題（非選擇題），測驗理解與應用。\n" + common +
                  '格式：{"prompt":"題目","answer":"參考答案（條列重點）","rubric":"評分指引：列出得分的關鍵點",'
                  '"explanation":"補充說明"}\n\n' + material)
    data = _extract_json(llm_text(prompt, 2000))
    if not data or not str(data.get("prompt", "")).strip():
        return None
    q = {"prompt": str(data["prompt"]).strip(), "explanation": str(data.get("explanation", "")).strip(),
         "question_type": desired}
    if desired == "選擇題":
        opts = [str(o).strip() for o in (data.get("options") or []) if str(o).strip()]
        ans = str(data.get("answer", "")).strip()
        if len(opts) != 4 or len(set(opts)) != 4:
            return None
        if ans not in opts:
            m = re.fullmatch(r"[（(]?([A-Da-d1-4])[）).]?", ans)
            if not m:
                return None
            ans = opts["ABCD1234".index(m.group(1).upper()) % 4]
        random.shuffle(opts)
        q.update(options=opts, answer=ans, rubric="")
    else:
        ans = data.get("answer", "")
        if isinstance(ans, list):
            ans = "\n".join("- " + str(x) for x in ans)
        q.update(options=[], answer=str(ans).strip(), rubric=str(data.get("rubric", "")).strip())
        if not q["answer"]:
            return None
    return q


# ---------------------------------------------------------------------- 雲端語音轉文字（OpenAI）
def _multipart(fields, file_field, filename, file_bytes, mime):
    boundary = "----notequiz" + uuid.uuid4().hex
    parts = []
    for k, v in fields.items():
        parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode("utf-8"))
    parts.append((f'--{boundary}\r\nContent-Disposition: form-data; name="{file_field}"; filename="{filename}"\r\n'
                  f"Content-Type: {mime}\r\n\r\n").encode("utf-8") + file_bytes + b"\r\n")
    parts.append(f"--{boundary}--\r\n".encode("utf-8"))
    return b"".join(parts), f"multipart/form-data; boundary={boundary}"


def _media_seconds(path):
    probe = shutil.which("ffprobe")
    if not probe:
        return None
    try:
        r = subprocess.run([probe, "-v", "error", "-show_entries", "format=duration", "-of",
                            "default=nw=1:nk=1", path], capture_output=True, text=True, timeout=60)
        return float(r.stdout.strip())
    except (OSError, ValueError, subprocess.SubprocessError):
        return None


def prepare_audio_chunks(path, workdir, seg_seconds=AUDIO_SEGMENT_SEC):
    """把長錄音壓成單聲道低位元率 mp3 並切段（每段遠小於 OpenAI 的 25 MB 上限）。
    回傳 [(檔案路徑, 起始秒數, 長度秒數或 None)]"""
    ffmpeg = shutil.which("ffmpeg")
    ext = os.path.splitext(path)[1].lower()
    if not ffmpeg:
        if os.path.getsize(path) <= OPENAI_AUDIO_LIMIT and ext in (".mp3", ".mp4", ".m4a", ".wav", ".ogg", ".flac"):
            return [(path, 0.0, None)]
        raise ValueError("這個錄音超過 25 MB，需要 ffmpeg 才能壓縮切段。部署時請在 packages.txt 加上 ffmpeg。")
    pattern = os.path.join(workdir, "part_%03d.mp3")
    cmd = [ffmpeg, "-v", "error", "-y", "-i", path, "-vn", "-ac", "1", "-ar", "16000", "-c:a", "libmp3lame",
           "-b:a", "32k", "-f", "segment", "-segment_time", str(seg_seconds), "-reset_timestamps", "1", pattern]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=3600)
    except subprocess.TimeoutExpired as e:
        raise ValueError("壓縮錄音花太久，請先把錄音剪短再上傳。") from e
    parts = sorted(glob.glob(os.path.join(workdir, "part_*.mp3")))
    if r.returncode != 0 or not parts:
        raise ValueError("無法讀取這個音檔（可能已損毀或格式不支援）。" + (r.stderr or "")[:200])
    return [(p, float(i * seg_seconds), _media_seconds(p)) for i, p in enumerate(parts)]


def _spread_text(text, offset, dur):
    """沒有時間戳記時，依字數把一段文字平均分配到這段錄音的時間範圍"""
    sents = split_sentences(text) or [text]
    total = max(1, sum(len(s) for s in sents))
    t, out = offset, []
    for s in sents:
        d = dur * len(s) / total
        out.append((t, t + d, s))
        t += d
    return out


def _openai_transcribe_bytes(cfg, data, language, prompt, offset, dur):
    key = cfg["keys"]["openai"][0]
    if not key:
        raise AIAuthError("語音轉文字需要 OpenAI API 金鑰。請在側邊欄「AI 設定」填入，"
                          "或把語音轉文字改成本機 faster-whisper（只能在自己的電腦用）。")
    _count_call(cfg, "openai")

    def post(fmt):
        fields = {"model": cfg["stt_model"], "response_format": fmt}
        if language:
            fields["language"] = language
        if prompt:
            fields["prompt"] = prompt
        body, ctype = _multipart(fields, "file", "audio.mp3", data, "audio/mpeg")
        return _http_post(OPENAI_URL + "/audio/transcriptions",
                          {"Authorization": "Bearer " + key, "Content-Type": ctype}, body, timeout=600)

    try:
        res = post("verbose_json")
    except AIError as e:
        if "response_format" not in str(e) and "verbose_json" not in str(e) and "HTTP 400" not in str(e):
            raise
        res = post("json")                      # 有些模型不提供時間戳記
    segs = [(offset + float(s.get("start", 0)), offset + float(s.get("end", 0)), (s.get("text") or "").strip())
            for s in (res.get("segments") or []) if (s.get("text") or "").strip()]
    if segs:
        return segs
    text = (res.get("text") or "").strip()
    return _spread_text(text, offset, dur or AUDIO_SEGMENT_SEC) if text else []


def read_audio_cloud(path, language="", hint="", progress=None):
    cfg = get_cfg()
    prompt = ("以下是繁體中文的課堂內容。" if language == "zh" else "") + (hint or "")[:200]
    segs = []
    with tempfile.TemporaryDirectory() as wd:
        chunks = prepare_audio_chunks(path, wd)
        for i, (p, offset, dur) in enumerate(chunks):
            with open(p, "rb") as f:
                segs += _openai_transcribe_bytes(cfg, f.read(), language, prompt, offset, dur)
            if progress:
                progress(int((i + 1) * 100 / len(chunks)))
    if not segs:
        raise ValueError("沒有辨識到任何語音內容。請確認錄音有聲音，或改選語言。")
    return segments_to_blocks([(s, e, t) for s, e, t in segs])


# ====================================================================== Markdown 轉 HTML／視窗排版
def _inline_html(s):
    s = html_lib.escape(s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s)
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", s)


def _is_sep_row(line):
    return "|" in line and "-" in line and re.fullmatch(r"[\s|:\-]+", line) is not None


def _cells(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


HTML_CSS = """
body{font-family:"Microsoft JhengHei","Noto Sans TC",sans-serif;max-width:860px;margin:2rem auto;padding:0 1rem;
line-height:1.75;color:#222}
h1{border-bottom:3px solid #1a237e;padding-bottom:.3rem;color:#1a237e}
h2{margin-top:2rem;border-left:6px solid #1a237e;padding-left:.6rem;color:#1a237e}
h3{margin-top:1.4rem;color:#37474f}
table{border-collapse:collapse;margin:.8rem 0;width:100%}th,td{border:1px solid #bbb;padding:.35rem .6rem;text-align:left;
vertical-align:top}th{background:#e8eaf6}blockquote{margin:.4rem 0;color:#777;border-left:3px solid #ccc;padding-left:.8rem}
code{background:#f3f3f3;padding:0 .25rem}ul{padding-left:1.4rem}
@media print{body{margin:0;max-width:none}}
"""


def md_to_html(md, title="筆記"):
    lines, out, i, in_list = md.splitlines(), [], 0, False

    def close_list():
        nonlocal in_list
        if in_list:
            out.append("</ul>")
            in_list = False

    while i < len(lines):
        s = lines[i].rstrip()
        i += 1
        if not s.strip():
            close_list()
            continue
        if s.lstrip().startswith("|"):
            close_list()
            rows = [s]
            while i < len(lines) and lines[i].lstrip().startswith("|"):
                rows.append(lines[i].rstrip())
                i += 1
            has_head = len(rows) > 1 and _is_sep_row(rows[1])
            body = [r for r in (rows[2:] if has_head else rows) if not _is_sep_row(r)]
            out.append("<table>")
            if has_head:
                out.append("<tr>" + "".join(f"<th>{_inline_html(c)}</th>" for c in _cells(rows[0])) + "</tr>")
            for r in body:
                out.append("<tr>" + "".join(f"<td>{_inline_html(c)}</td>" for c in _cells(r)) + "</tr>")
            out.append("</table>")
            continue
        m = re.match(r"^(#{1,6})\s+(.*)", s)
        if m:
            close_list()
            lv = len(m.group(1))
            out.append(f"<h{lv}>{_inline_html(m.group(2))}</h{lv}>")
            continue
        m = re.match(r"^\s*(?:[-*•]|\d+[.)])\s+(.*)", s)
        if m:
            if not in_list:
                out.append("<ul>")
                in_list = True
            out.append(f"<li>{_inline_html(m.group(1))}</li>")
            continue
        close_list()
        if s.lstrip().startswith(">"):
            out.append(f"<blockquote>{_inline_html(s.lstrip()[1:].strip())}</blockquote>")
        else:
            out.append(f"<p>{_inline_html(s)}</p>")
    close_list()
    return (f"<!DOCTYPE html><html lang='zh-Hant'><head><meta charset='utf-8'><title>{html_lib.escape(title)}</title>"
            f"<style>{HTML_CSS}</style></head><body>\n" + "\n".join(out) + "\n</body></html>")


def build_export_md(notes):
    out, cur_src, cur_sec = [], None, None
    for n in notes:
        if n["src_id"] != cur_src:
            out.append(f"# {n['src_name']}\n")
            cur_src, cur_sec = n["src_id"], None
        if n["heading"].startswith(OVERVIEW_TAG):
            body = re.sub(r"(?m)^(#{1,5}) ", lambda m: "#" + m.group(1) + " ", n["content"])
            out.append(f"## 總覽\n\n{body}\n")
            continue
        sec = section_of(n["location"], 2)
        if sec != cur_sec:
            if sec:
                out.append(f"## {sec}\n")
            cur_sec = sec
        out.append(f"### {n['heading']}（{n['status']}）\n\n{n['content']}\n\n> 來源：{n['location']}\n")
    return "\n".join(out)


def make_question(content, freq, pool):
    for sent in split_sentences(content):
        if len(sent) < 8:
            continue
        cands = {t for t in extract_terms(sent) if freq[t] >= 2}
        if not cands:
            continue
        ans = max(cands, key=lambda t: (freq[t] * len(t) ** 2, len(t)))
        low = sent.lower()
        distract = [t for t in pool if t != ans and t not in low and ans not in t and t not in ans
                    and is_cjk(t) == is_cjk(ans) and abs(len(t) - len(ans)) <= 1]
        random.shuffle(distract)
        opts = [ans] + distract[:3]
        if len(opts) < 3:
            continue
        random.shuffle(opts)
        prompt = re.sub(re.escape(ans), "＿＿＿", sent, flags=re.I)
        return {"prompt": prompt, "options": opts, "answer": ans, "explanation": sent}
    return None


def make_written_question(heading, content):
    sents = split_sentences(content)
    if not sents:
        return None
    key_sent = sents[0]
    prompt = f"請依據「{heading}」的重點，說明並分析：{key_sent}"
    answer = "\n".join("- " + s for s in sents[:3])
    return {
        "prompt": prompt,
        "options": [],
        "answer": answer,
        "explanation": "\n".join(sents[:4]),
        "question_type": "非選題",
        "rubric": "能清楚陳述核心概念、條列重點與邏輯關聯即為達標。"
    }


# ====================================================================== 讀取各種素材
class TextExtractor(HTMLParser):
    def __init__(self):
        super().__init__()
        self.title, self.parts, self._skip, self._in_title = "", [], 0, False

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "noscript"):
            self._skip += 1
        elif tag == "title":
            self._in_title = True

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript") and self._skip > 0:
            self._skip -= 1
        elif tag == "title":
            self._in_title = False

    def handle_data(self, data):
        s = data.strip()
        if not s:
            return
        if self._in_title:
            self.title += s
        elif self._skip == 0:
            self.parts.append(s)


def read_txt(path):
    with open(path, "rb") as f:
        raw = f.read(MAX_FILE + 1)
    if len(raw) > MAX_FILE:
        raise ValueError("檔案超過 30 MB，請先拆小一點。")
    text = None
    for enc in ("utf-8-sig", "big5", "gb18030"):
        try:
            text = raw.decode(enc)
            break
        except UnicodeDecodeError:
            continue
    if text is None:
        text = raw.decode("utf-8", errors="replace")
    blocks, cur, start = [], [], 1
    for i, line in enumerate(text.splitlines(), 1):
        if line.strip():
            if not cur:
                start = i
            cur.append(line.strip())
        elif cur:
            blocks.append(("\n".join(cur), f"第{start}行起"))
            cur = []
    if cur:
        blocks.append(("\n".join(cur), f"第{start}行起"))
    return blocks


def ollama_vision_transcribe(image_bytes, model, prompt=None):
    if not model.strip():
        raise ValueError("尚未設定 Ollama 視覺模型名稱。")
    payload = {
        "model": model.strip(),
        "prompt": prompt or VISION_PROMPT,
        "images": [base64.b64encode(image_bytes).decode("ascii")],
        "stream": False,
        "options": {"temperature": 0}
    }
    result = ollama_request("/api/generate", payload, timeout=300)
    if result.get("error"):
        raise RuntimeError(f"Ollama 回報錯誤：{result['error']}")
    text = _clean_reply(result.get("response", ""))
    if not text:
        raise ValueError("Ollama 視覺模型沒有回傳辨識文字，請檢查模型或圖片品質。")
    return text


def image_to_bytes(path):
    if Image is None:
        raise ValueError("讀取圖片需要 Pillow，請執行：py -m pip install pillow")
    with Image.open(path) as im:
        im.load()
        im = im.convert("RGB")
        im.thumbnail((2400, 2400))
        buffer = io.BytesIO()
        im.save(buffer, format="PNG")
        return buffer.getvalue()


def read_pdf(path, use_vision=False, vision_model="qwen3-vl:4b", warn=None):
    if fitz is None:
        raise ValueError("PDF 讀取需要 PyMuPDF，請執行：py -m pip install pymupdf")
    if use_vision and Image is None:
        raise ValueError("使用視覺模型處理 PDF 需要 Pillow，請執行：py -m pip install pillow")

    blocks, skipped = [], []
    with fitz.open(path) as doc:
        if doc.needs_pass:
            raise ValueError("這份 PDF 有密碼保護，無法讀取。")

        toc = doc.get_toc() or []
        toc_by_page = {}
        for level, title, page_no, *rest in toc:
            toc_by_page.setdefault(int(page_no), []).append((int(level), str(title)))

        for i, page in enumerate(doc, 1):
            raw_dict = page.get_text("dict")
            spans = []
            sizes = []
            for block in raw_dict.get("blocks", []):
                for line in block.get("lines", []):
                    for span in line.get("spans", []):
                        st = (span.get("text") or "").strip()
                        if st:
                            spans.append((float(span.get("size", 0)), st))
                            sizes.append(float(span.get("size", 0)))
            median_size = sorted(sizes)[len(sizes) // 2] if sizes else 0
            font_heads = []
            seen_heads = set()
            for size, st in spans:
                if median_size and size >= median_size * 1.18 and len(st) <= 120 and st not in seen_heads:
                    font_heads.append(st)
                    seen_heads.add(st)

            extracted = page.get_text().strip()
            toc_heads = [title for _, title in toc_by_page.get(i, [])]
            injected = ["#" * min(max(level, 1), 3) + " " + title for level, title in toc_by_page.get(i, [])]
            injected += ["## " + h for h in font_heads if h not in toc_heads]
            text = ("\n".join(injected) + "\n" + extracted).strip() if injected else extracted

            layer_bad = bool(extracted) and looks_like_garbled(extracted)
            if len(re.sub(r"\s+", "", text)) < 8 or layer_bad:
                # 掃描頁／手寫頁，或文字層本身就是亂碼（字型編碼錯誤、手寫 App 附的低品質辨識層）→ 轉成圖片再辨識
                if use_vision:
                    pix = page.get_pixmap(matrix=fitz.Matrix(2, 2), alpha=False)
                    try:
                        text = vision_transcribe(pix.tobytes("png"))
                    except AICapError as e:
                        if not blocks:
                            raise
                        if warn:
                            warn(f"{e}　第 {i} 頁起尚未辨識。")
                        break
                    loc_label = f"第{i}頁（AI 視覺辨識）"
                else:
                    zoom = min(300 / 72, OCR_MAX_SIDE / max(page.rect.width, page.rect.height, 1))
                    pix = page.get_pixmap(matrix=fitz.Matrix(zoom, zoom), alpha=False)
                    with Image.open(io.BytesIO(pix.tobytes("png"))) as page_im:
                        text, _why = ocr_image_checked(page_im)
                    if not text:                       # 手寫或品質太差
                        skipped.append(i)
                        continue
                    loc_label = f"第{i}頁（OCR）"
            else:
                loc_label = f"第{i}頁"

            if text.strip():
                blocks.append((text.strip(), loc_label))

    if skipped:
        msg = (f"{fmt_pages(skipped)}是手寫或品質太差的掃描內容，沒有 AI 無法可靠辨識，"
               f"為了避免亂碼，這些頁面已略過。\n{HANDWRITING_HINT}")
        if not blocks:
            raise ValueError(msg)
        if warn:
            warn(msg)
    if not blocks:
        raise ValueError("PDF 沒有可辨識的文字。")
    return blocks


def read_image(path, use_vision=False, vision_model="qwen3-vl:4b"):
    if Image is None:
        raise ValueError("讀取圖片需要 Pillow，請執行：py -m pip install pillow")
    if use_vision:
        image_bytes = image_to_bytes(path)
        text = vision_transcribe(image_bytes)
        if not text.strip():
            raise ValueError("圖片中沒有辨識到文字，請換一張較清楚的照片。")
        return [(text.strip(), "圖片辨識（AI 視覺）")]

    with Image.open(path) as im:
        im.load()
        im = im.convert("RGB")
        text, why = ocr_image_checked(im)
    if not text:
        raise ValueError(f"這張圖片無法可靠辨識：{why}。\n{HANDWRITING_HINT}")
    return [(text.strip(), "圖片 OCR（Tesseract）")]


AUDIO_EXT = (".mp3", ".m4a", ".wav", ".flac", ".ogg", ".aac", ".wma", ".mp4")
WHISPER_SIZES = ["tiny", "base", "small", "medium", "large-v3"]
WHISPER_LANGS = {"中文": "zh", "英文": "en", "自動偵測": ""}


def fmt_time(sec):
    sec = int(sec)
    return f"{sec // 3600:02d}:{sec % 3600 // 60:02d}:{sec % 60:02d}"


NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
WHISPER_PROC = []
WHISPER_CANCEL = threading.Event()
_WHISPER_PY = {}

WORKER_CODE = r"""
import sys, json

def send(**kw):
    sys.stdout.write("@@" + json.dumps(kw) + "\n")
    sys.stdout.flush()

def main():
    path, model_name, language = sys.argv[1], sys.argv[2], sys.argv[3]
    try:
        from faster_whisper import WhisperModel
    except ImportError:
        send(t="error", kind="nolib", msg="faster-whisper not installed")
        return 2
    send(t="loading")
    try:
        model = WhisperModel(model_name, device="cpu", compute_type="int8")
    except Exception as e:
        send(t="error", kind="model", msg=type(e).__name__ + ": " + str(e)[:300])
        return 3
    kw = {"beam_size": 5, "vad_filter": True}
    if language:
        kw["language"] = language
    if language == "zh":
        kw["initial_prompt"] = "以下是繁體中文的課堂內容。"
    try:
        segments, info = model.transcribe(path, **kw)
        total = getattr(info, "duration", 0) or 0
        send(t="info", total=total)
        for seg in segments:
            text = seg.text.strip()
            if text:
                send(t="seg", start=seg.start, end=seg.end, text=text, total=total)
    except Exception as e:
        send(t="error", kind="decode", msg=type(e).__name__ + ": " + str(e)[:300])
        return 4
    send(t="done")
    return 0

sys.exit(main())
"""


def run_quiet(args, timeout):
    try:
        return subprocess.run(args, capture_output=True, text=True, encoding="utf-8", errors="replace",
                              timeout=timeout, creationflags=NO_WINDOW)
    except (OSError, subprocess.SubprocessError):
        return None


def python_has_whisper(exe):
    r = run_quiet([exe, "-c", "import faster_whisper"], 90)
    return r is not None and r.returncode == 0


def launcher_python(ver):
    r = run_quiet(["py", f"-{ver}", "-c", "import sys; print(sys.executable)"], 20)
    if r is None or r.returncode != 0:
        return None
    lines = r.stdout.strip().splitlines()
    return lines[-1] if lines and os.path.isfile(lines[-1]) else None


def find_whisper_python(custom=""):
    custom = (custom or "").strip().strip('"')
    if custom in _WHISPER_PY:
        return _WHISPER_PY[custom]
    if custom:
        if not os.path.isfile(custom):
            raise ValueError(f"找不到你指定的 Python：{custom}")
        if not python_has_whisper(custom):
            raise ValueError("你指定的 Python 沒有安裝 faster-whisper。\n"
                             "請執行：<該 Python> -m pip install faster-whisper")
        found = custom
    else:
        found = None
        for c in [sys.executable] + [launcher_python(v) for v in ("3.12", "3.13", "3.11", "3.10")]:
            if c and python_has_whisper(c):
                found = c
                break
        if found is None:
            raise ValueError("找不到已安裝 faster-whisper 的 Python。\n"
                             "請先執行：py -3.12 -m pip install faster-whisper\n"
                             "（或在「Python 路徑」欄位填入已安裝它的 python.exe 路徑）")
    _WHISPER_PY[custom] = found
    return found


def segments_to_blocks(segs):
    blocks, buf, start, end, length = [], [], 0.0, 0.0, 0
    for s, e, t in segs:
        if not buf:
            start = s
        buf.append(t)
        end, length = e, length + len(t)
        if length >= CHUNK_SIZE:
            blocks.append(("\n".join(buf), f"{fmt_time(start)}–{fmt_time(end)}"))
            buf, length = [], 0
    if buf:
        blocks.append(("\n".join(buf), f"{fmt_time(start)}–{fmt_time(end)}"))
    return blocks


def read_audio(path, model_name="small", language="", progress=None, python_exe=""):
    py = find_whisper_python(python_exe)
    script = os.path.join(tempfile.gettempdir(), "note_quiz_whisper_worker.py")
    with open(script, "w", encoding="utf-8") as f:
        f.write(WORKER_CODE)
    env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONUTF8="1", HF_HUB_DISABLE_PROGRESS_BARS="1")
    model_name = (model_name or "small").strip()
    proc = subprocess.Popen([py, script, path, model_name, language], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env=env, creationflags=NO_WINDOW)
    WHISPER_PROC[:] = [proc]
    segs, err, tail = [], None, []
    try:
        for raw in proc.stdout:
            line = raw.decode("utf-8", errors="replace").rstrip()
            if not line.startswith("@@"):
                tail = (tail + [line[:300]])[-8:]
                continue
            try:
                m = json.loads(line[2:])
            except ValueError:
                continue
            if m.get("t") == "seg":
                segs.append((m["start"], m["end"], m["text"]))
                if progress and m.get("total"):
                    progress(min(100, int(m["end"] * 100 / m["total"])))
            elif m.get("t") == "error":
                err = m
    finally:
        proc.stdout.close()
        proc.wait()
        WHISPER_PROC.clear()
    if WHISPER_CANCEL.is_set():
        raise RuntimeError("已取消語音轉文字。")
    if err:
        kind, msg = err.get("kind"), err.get("msg", "")
        if kind == "nolib":
            raise ValueError("選到的 Python 沒有安裝 faster-whisper。")
        if kind == "model":
            raise RuntimeError(
                f"無法載入 Whisper 模型「{model_name}」。\n第一次使用需要連網下載模型；如果網路被中斷，"
                "請換個網路（例如手機熱點）再試，或先手動下載模型，再把資料夾路徑填進「模型」欄位。\n"
                f"（原始訊息：{msg}）")
        raise RuntimeError(f"無法解碼或辨識這個音檔：{msg}")
    if proc.returncode != 0 and not segs:
        raise RuntimeError(f"語音轉文字程序異常結束（代碼 {proc.returncode}）。\n" + "\n".join(tail))
    if not segs:
        raise ValueError("沒有辨識到任何語音內容。請確認錄音有聲音，或改選語言、換較大的模型。")
    return segments_to_blocks(segs)


def read_file(path, use_vision=False, vision_model="",
              whisper_model="small", whisper_lang="", progress=None, whisper_py="", warn=None, hint=""):
    if not os.path.isfile(path):
        raise FileNotFoundError("找不到檔案。")
    if os.path.getsize(path) == 0:
        raise ValueError("這是空檔案。")
    ext = os.path.splitext(path)[1].lower()
    if ext in (".txt", ".md"):
        return "文字檔", read_txt(path)
    if ext == ".pdf":
        return "PDF", read_pdf(path, use_vision, vision_model, warn)
    if ext in (".png", ".jpg", ".jpeg", ".bmp", ".tif", ".tiff", ".webp"):
        return "圖片", read_image(path, use_vision, vision_model)
    if ext in AUDIO_EXT:
        if get_cfg()["stt"] == "openai":
            return "錄音", read_audio_cloud(path, whisper_lang, hint, progress)
        return "錄音", read_audio(path, whisper_model, whisper_lang, progress, whisper_py)
    raise ValueError(f"不支援的檔案類型：{ext or '（無副檔名）'}")


def _check_public_url(url):
    """網站公開後，不能讓陌生人用它去抓主機內部或本機的網址"""
    if _secret("SINGLE_USER").lower() in ("1", "true", "yes"):
        return
    p = urlparse(url)
    if p.scheme not in ("http", "https") or not p.hostname:
        raise ValueError("只支援 http／https 網址。")
    try:
        infos = socket.getaddrinfo(p.hostname, p.port or (443 if p.scheme == "https" else 80), proto=socket.IPPROTO_TCP)
    except socket.gaierror as e:
        raise ValueError("找不到這個網址的主機。") from e
    for info in infos:
        if not ipaddress.ip_address(info[4][0]).is_global:
            raise ValueError("基於安全，不能抓取內部網路或本機位址。")


class _SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        _check_public_url(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def fetch_page(url):
    _check_public_url(url)
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (NoteQuiz)"})
    with urllib.request.build_opener(_SafeRedirect).open(req, timeout=10) as resp:
        ctype = resp.headers.get_content_type()
        charset = resp.headers.get_content_charset()
        data = resp.read(MAX_DOWNLOAD + 1)
    if len(data) > MAX_DOWNLOAD:
        raise ValueError("網頁超過 5 MB，已停止下載。")
    if ctype not in ("text/html", "application/xhtml+xml", "text/plain"):
        raise ValueError(f"這個網址不是網頁文字（類型：{ctype}）。")
    try:
        html = data.decode(charset or "utf-8", errors="replace")
    except LookupError:
        html = data.decode("utf-8", errors="replace")
    p = TextExtractor()
    p.feed(html)
    body = "\n".join(p.parts) if ctype != "text/plain" else html
    if not body.strip():
        raise ValueError("這個網頁沒有可抓取的文字（可能由 JavaScript 動態產生）。")
    return p.title or url, [(body, url)]


# ====================================================================== 資料庫
def now():
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


class Store:
    def __init__(self, path):
        self.memory_only = False
        try:
            self.db = sqlite3.connect(path, check_same_thread=False, timeout=30)
            self.db.row_factory = sqlite3.Row
            self.db.execute("PRAGMA foreign_keys=ON")
            self.db.executescript(SCHEMA)
            self._safe_migrate(path)
        except sqlite3.Error:
            self.memory_only = True
            self.db = sqlite3.connect(":memory:", check_same_thread=False)
            self.db.row_factory = sqlite3.Row
            self.db.executescript(SCHEMA)

    def _safe_migrate(self, path):
        if path != ":memory:" and os.path.isfile(path):
            backup = path + ".pre_notequiz_upgrade.bak"
            if not os.path.exists(backup):
                try:
                    dst = sqlite3.connect(backup)
                    self.db.backup(dst)
                    dst.close()
                except sqlite3.Error:
                    pass
        with self.db:
            # 課程分類安全遷移：舊資料保留並歸入「未分類」。
            self.db.execute("INSERT OR IGNORE INTO courses(course_name, created_at) VALUES(?,?)", ("未分類", now()))
            uncategorized = self.db.execute("SELECT course_id FROM courses WHERE course_name='未分類'").fetchone()[0]
            scols = {r[1] for r in self.db.execute("PRAGMA table_info(sources)")}
            if "course_id" not in scols:
                self.db.execute("ALTER TABLE sources ADD COLUMN course_id INTEGER")
            ncols0 = {r[1] for r in self.db.execute("PRAGMA table_info(notes)")}
            if "course_id" not in ncols0:
                self.db.execute("ALTER TABLE notes ADD COLUMN course_id INTEGER")
            qcols0 = {r[1] for r in self.db.execute("PRAGMA table_info(questions)")}
            if "course_id" not in qcols0:
                self.db.execute("ALTER TABLE questions ADD COLUMN course_id INTEGER")
            self.db.execute("UPDATE sources SET course_id=? WHERE course_id IS NULL", (uncategorized,))
            self.db.execute("""UPDATE notes SET course_id=(SELECT s.course_id FROM chunks c JOIN sources s
                               ON s.source_id=c.source_id WHERE c.chunk_id=notes.chunk_id)
                               WHERE course_id IS NULL""")
            self.db.execute("""UPDATE questions SET course_id=(SELECT course_id FROM notes
                               WHERE notes.note_id=questions.note_id) WHERE course_id IS NULL""")
            qcols = {r[1] for r in self.db.execute("PRAGMA table_info(questions)")}
            if "question_type" not in qcols:
                self.db.execute("ALTER TABLE questions ADD COLUMN question_type TEXT DEFAULT '選擇題'")
            if "rubric" not in qcols:
                self.db.execute("ALTER TABLE questions ADD COLUMN rubric TEXT DEFAULT ''")
            ncols = {r[1] for r in self.db.execute("PRAGMA table_info(notes)")}
            if "custom_title" not in ncols:
                self.db.execute("ALTER TABLE notes ADD COLUMN custom_title TEXT DEFAULT ''")
            self.db.execute("""INSERT OR IGNORE INTO note_source_links(note_id,chunk_id,source_role,created_at)
                              SELECT note_id,chunk_id,'primary',? FROM notes WHERE chunk_id IS NOT NULL""", (now(),))
            self.db.execute("""INSERT OR IGNORE INTO review_schedule(note_id,due_at,interval_days,repetitions,ease_factor)
                              SELECT note_id,?,0,0,2.5 FROM notes""", (now(),))

    def courses(self):
        return self.db.execute("SELECT course_id, course_name FROM courses ORDER BY course_name COLLATE NOCASE").fetchall()

    def add_course(self, name):
        name = (name or "").strip()
        if not name:
            raise ValueError("課程名稱不可空白。")
        with self.db:
            self.db.execute("INSERT INTO courses(course_name, created_at) VALUES(?,?)", (name, now()))

    def rename_course(self, course_id, name):
        name = (name or "").strip()
        if not name:
            raise ValueError("課程名稱不可空白。")
        with self.db:
            self.db.execute("UPDATE courses SET course_name=? WHERE course_id=?", (name, int(course_id)))

    def assign_source_course(self, source_id, course_id):
        with self.db:
            self.db.execute("UPDATE sources SET course_id=? WHERE source_id=?", (int(course_id), int(source_id)))
            self.db.execute("""UPDATE notes SET course_id=? WHERE note_id IN
                               (SELECT DISTINCT l.note_id FROM note_source_links l JOIN chunks c
                                ON c.chunk_id=l.chunk_id WHERE c.source_id=?)""", (int(course_id), int(source_id)))
            self.db.execute("""UPDATE questions SET course_id=(SELECT course_id FROM notes
                               WHERE notes.note_id=questions.note_id) WHERE note_id IN
                               (SELECT DISTINCT l.note_id FROM note_source_links l JOIN chunks c
                                ON c.chunk_id=l.chunk_id WHERE c.source_id=?)""", (int(source_id),))

    def assign_note_course(self, note_id, course_id):
        with self.db:
            self.db.execute("UPDATE notes SET course_id=? WHERE note_id=?", (int(course_id), int(note_id)))
            self.db.execute("UPDATE questions SET course_id=? WHERE note_id=?", (int(course_id), int(note_id)))

    def course_name(self, course_id):
        row = self.db.execute("SELECT course_name FROM courses WHERE course_id=?", (course_id,)).fetchone()
        return row[0] if row else "未分類"

    def source_exists(self, name, kind):
        return self.db.execute("SELECT 1 FROM sources WHERE name=? AND kind=?", (name, kind)).fetchone() is not None

    def add_source(self, name, kind, chunks, course_id=None):
        with self.db:
            sid = self.db.execute("INSERT INTO sources(name,kind,added,course_id) VALUES(?,?,?,?)", (name, kind, now(), course_id)).lastrowid
            self.db.executemany("INSERT INTO chunks(source_id,text,location) VALUES(?,?,?)",
                                [(sid, t, l) for t, l in chunks])
        return sid

    def sources(self):
        return self.db.execute(
            "SELECT s.source_id, s.name, s.kind, s.course_id, COUNT(c.chunk_id) AS n FROM sources s "
            "LEFT JOIN chunks c ON c.source_id=s.source_id GROUP BY s.source_id ORDER BY s.source_id").fetchall()

    def delete_source(self, sid):
        with self.db:
            note_ids = [r[0] for r in self.db.execute(
                "SELECT DISTINCT note_id FROM note_source_links WHERE chunk_id IN "
                "(SELECT chunk_id FROM chunks WHERE source_id=?)", (sid,))]
            for nid in note_ids:
                remaining = self.db.execute(
                    "SELECT COUNT(*) FROM note_source_links l JOIN chunks c ON c.chunk_id=l.chunk_id "
                    "WHERE l.note_id=? AND c.source_id<>?", (nid, sid)).fetchone()[0]
                if remaining == 0:
                    self.db.execute("DELETE FROM attempts WHERE question_id IN (SELECT question_id FROM questions WHERE note_id=?)", (nid,))
                    self.db.execute("DELETE FROM wrong_answers WHERE note_id=?", (nid,))
                    self.db.execute("DELETE FROM questions WHERE note_id=?", (nid,))
                    self.db.execute("DELETE FROM review_schedule WHERE note_id=?", (nid,))
                    self.db.execute("DELETE FROM note_source_links WHERE note_id=?", (nid,))
                    self.db.execute("DELETE FROM notes WHERE note_id=?", (nid,))
                else:
                    replacement = self.db.execute(
                        "SELECT c.chunk_id FROM note_source_links l JOIN chunks c ON c.chunk_id=l.chunk_id "
                        "WHERE l.note_id=? AND c.source_id<>? ORDER BY l.link_id LIMIT 1", (nid, sid)).fetchone()
                    if replacement:
                        self.db.execute("UPDATE notes SET chunk_id=? WHERE note_id=?", (replacement[0], nid))
                    self.db.execute("DELETE FROM note_source_links WHERE note_id=? AND chunk_id IN "
                                    "(SELECT chunk_id FROM chunks WHERE source_id=?)", (nid, sid))
            self.db.execute("DELETE FROM note_source_links WHERE chunk_id IN (SELECT chunk_id FROM chunks WHERE source_id=?)", (sid,))
            self.db.execute("DELETE FROM chunks WHERE source_id=?", (sid,))
            self.db.execute("DELETE FROM source_raw WHERE source_id=?", (sid,))
            self.db.execute("DELETE FROM sources WHERE source_id=?", (sid,))

    def chunk_texts(self):
        return [r[0] for r in self.db.execute("SELECT text FROM chunks")]

    def chunk_rows(self, ids=None, only_new=False):
        sql = ("SELECT c.chunk_id, c.source_id, s.name, c.location, c.text FROM chunks c "
               "JOIN sources s ON s.source_id=c.source_id")
        where, args = [], ()
        if only_new:
            sql += " LEFT JOIN notes n ON n.chunk_id=c.chunk_id"
            where.append("n.note_id IS NULL")
        if ids is not None:
            ids = tuple(ids)
            where.append("c.source_id IN (%s)" % ",".join("?" * len(ids)))
            args = ids
        if where:
            sql += " WHERE " + " AND ".join(where)
        return [tuple(r) for r in self.db.execute(sql + " ORDER BY c.chunk_id", args)]

    def locations(self, sid):
        return [r[0] for r in self.db.execute(
            "SELECT location FROM chunks WHERE source_id=? ORDER BY chunk_id", (sid,))]

    @staticmethod
    def _scope(ids):
        if ids is None:
            return "1=1", ()
        ids = tuple(ids)
        return ("chunk_id IN (SELECT chunk_id FROM chunks WHERE source_id IN (%s))" % ",".join("?" * len(ids))), ids

    def count_notes(self, ids=None):
        cond, args = self._scope(ids)
        return self.db.execute(f"SELECT COUNT(*) FROM notes WHERE {cond}", args).fetchone()[0]

    def replace_notes(self, ids, rows):
        cond, args = self._scope(ids)
        with self.db:
            self.db.execute("DELETE FROM attempts WHERE question_id IN (SELECT question_id FROM questions "
                            f"WHERE note_id IN (SELECT note_id FROM notes WHERE {cond}))", args)
            self.db.execute(f"DELETE FROM questions WHERE note_id IN (SELECT note_id FROM notes WHERE {cond})", args)
            self.db.execute(f"DELETE FROM wrong_answers WHERE note_id IN (SELECT note_id FROM notes WHERE {cond})", args)
            old_ids = [r[0] for r in self.db.execute(f"SELECT note_id FROM notes WHERE {cond}", args)]
            if old_ids:
                marks = ",".join("?" * len(old_ids))
                self.db.execute(f"DELETE FROM note_source_links WHERE note_id IN ({marks})", old_ids)
                self.db.execute(f"DELETE FROM review_schedule WHERE note_id IN ({marks})", old_ids)
            self.db.execute(f"DELETE FROM notes WHERE {cond}", args)
            for cid, heading, content in rows:
                nid = self.db.execute("""INSERT INTO notes(chunk_id,heading,content,course_id)
                                     VALUES(?,?,?,(SELECT s.course_id FROM chunks c JOIN sources s
                                                   ON s.source_id=c.source_id WHERE c.chunk_id=?))""",
                                 (cid, heading, content, cid)).lastrowid
                self.db.execute("INSERT OR IGNORE INTO note_source_links(note_id,chunk_id,source_role,created_at) VALUES(?,?,?,?)", (nid, cid, "primary", now()))
                self.db.execute("INSERT OR IGNORE INTO review_schedule(note_id,due_at) VALUES(?,?)", (nid, now()))

    def add_notes(self, rows):
        with self.db:
            for cid, heading, content in rows:
                nid = self.db.execute("""INSERT INTO notes(chunk_id,heading,content,course_id)
                                     VALUES(?,?,?,(SELECT s.course_id FROM chunks c JOIN sources s
                                                   ON s.source_id=c.source_id WHERE c.chunk_id=?))""",
                                 (cid, heading, content, cid)).lastrowid
                self.db.execute("INSERT OR IGNORE INTO note_source_links(note_id,chunk_id,source_role,created_at) VALUES(?,?,?,?)", (nid, cid, "primary", now()))
                self.db.execute("INSERT OR IGNORE INTO review_schedule(note_id,due_at) VALUES(?,?)", (nid, now()))

    def update_note(self, nid, heading, content):
        with self.db:
            self.db.execute("UPDATE notes SET heading=?, content=? WHERE note_id=?", (heading, content, nid))

    def link_note_sources(self, nid, chunk_ids, role="support"):
        with self.db:
            self.db.executemany("INSERT OR IGNORE INTO note_source_links(note_id,chunk_id,source_role,created_at) VALUES(?,?,?,?)",
                                [(nid, int(cid), role, now()) for cid in chunk_ids])

    def note_sources(self, nid):
        return self.db.execute("SELECT s.source_id,s.name,s.kind,c.chunk_id,c.location,c.text,l.source_role "
                               "FROM note_source_links l JOIN chunks c ON c.chunk_id=l.chunk_id "
                               "JOIN sources s ON s.source_id=c.source_id WHERE l.note_id=? ORDER BY l.link_id", (nid,)).fetchall()

    def due_notes(self):
        return self.db.execute(self.NOTE_SQL + " JOIN review_schedule rs ON rs.note_id=n.note_id "
                               "WHERE rs.due_at<=? ORDER BY rs.due_at", (now(),)).fetchall()

    NOTE_SQL = ("SELECT n.note_id, n.heading, n.content, n.status, s.source_id AS src_id, "
                "s.name AS src_name, s.kind AS src_kind, n.course_id, "
                "c.location, c.text AS src_text FROM notes n JOIN chunks c ON n.chunk_id=c.chunk_id "
                "JOIN sources s ON c.source_id=s.source_id")

    def notes(self, status=None):
        if status:
            return self.db.execute(self.NOTE_SQL + " WHERE n.status=? ORDER BY n.note_id", (status,)).fetchall()
        return self.db.execute(self.NOTE_SQL + " ORDER BY n.note_id").fetchall()

    def note(self, nid):
        return self.db.execute(self.NOTE_SQL + " WHERE n.note_id=?", (nid,)).fetchone()

    def questions_of(self, nid):
        return self.db.execute("SELECT * FROM questions WHERE note_id=? ORDER BY question_id", (nid,)).fetchall()

    def add_question(self, nid, q):
        with self.db:
            self.db.execute("INSERT INTO questions(note_id,prompt,options,answer,explanation,question_type,rubric,course_id) VALUES(?,?,?,?,?,?,?,(SELECT course_id FROM notes WHERE note_id=?))",
                            (nid, q["prompt"], json.dumps(q.get("options", []), ensure_ascii=False), q.get("answer", ""),
                             q.get("explanation", ""), q.get("question_type", "選擇題"), q.get("rubric", ""), nid))

    def add_attempt(self, qid, nid, user, correct, conf, status):
        with self.db:
            self.db.execute("INSERT INTO attempts(question_id,user_answer,correct,confidence,ts) VALUES(?,?,?,?,?)",
                            (qid, user, int(correct), conf, now()))
            self.db.execute("UPDATE notes SET status=? WHERE note_id=?", (status, nid))
            if not correct:
                row = self.db.execute("SELECT answer,explanation FROM questions WHERE question_id=?", (qid,)).fetchone()
                attempt_id = self.db.execute("SELECT last_insert_rowid()").fetchone()[0]
                self.db.execute("INSERT INTO wrong_answers(attempt_id,question_id,note_id,user_answer,correct_answer,explanation,created_at) VALUES(?,?,?,?,?,?,?)",
                                (attempt_id, qid, nid, user, row[0] if row else "", row[1] if row else "", now()))
            rs = self.db.execute("SELECT interval_days,repetitions,ease_factor FROM review_schedule WHERE note_id=?", (nid,)).fetchone()
            interval, reps, ease = (float(rs[0]), int(rs[1]), float(rs[2])) if rs else (0.0, 0, 2.5)
            quality = 0 if not correct else (5 if conf == 0 else (3 if conf == 1 else 2))
            if quality < 3:
                reps, interval = 0, 1.0
            else:
                reps += 1
                interval = 1.0 if reps == 1 else (6.0 if reps == 2 else max(1.0, interval * ease))
                ease = max(1.3, ease + (0.1 - (5 - quality) * (0.08 + (5 - quality) * 0.02)))
            due = (datetime.now() + timedelta(days=interval)).strftime("%Y-%m-%d %H:%M:%S")
            self.db.execute("INSERT INTO review_schedule(note_id,due_at,interval_days,repetitions,ease_factor,last_review) VALUES(?,?,?,?,?,?) "
                            "ON CONFLICT(note_id) DO UPDATE SET due_at=excluded.due_at,interval_days=excluded.interval_days,"
                            "repetitions=excluded.repetitions,ease_factor=excluded.ease_factor,last_review=excluded.last_review",
                            (nid, due, interval, reps, ease, now()))

    def get_translations(self, keys):
        keys = list(dict.fromkeys(keys))
        out = {}
        for i in range(0, len(keys), 500):
            part = keys[i:i + 500]
            for r in self.db.execute("SELECT tkey,text FROM translations WHERE tkey IN (%s)" % ",".join("?" * len(part)), part):
                out[r[0]] = r[1]
        return out

    def put_translations(self, rows):
        with self.db:
            self.db.executemany("INSERT OR REPLACE INTO translations(tkey,target,text,created_at) VALUES(?,?,?,?)",
                                [(k, t, x, now()) for k, t, x in rows])

    def set_raw(self, source_id, raw_text):
        with self.db:
            self.db.execute("INSERT OR REPLACE INTO source_raw(source_id,raw_text) VALUES(?,?)", (int(source_id), raw_text))

    def get_raw(self, source_id):
        r = self.db.execute("SELECT raw_text FROM source_raw WHERE source_id=?", (int(source_id),)).fetchone()
        return r[0] if r else ""

    def stats(self):
        d = {s: 0 for s in STATUS_ORDER}
        for r in self.db.execute("SELECT status, COUNT(*) FROM notes GROUP BY status"):
            d[r[0]] = r[1]
        return d


def db_backup_bytes(store):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "backup.db")
        dst = sqlite3.connect(p)
        try:
            store.db.backup(dst)
        finally:
            dst.close()
        with open(p, "rb") as f:
            return f.read()


def restore_db(store, target_path, data):
    """驗證上傳的檔案真的是本程式的資料庫，再取代目前的工作區"""
    if not data.startswith(b"SQLite format 3"):
        raise ValueError("這不是有效的備份檔（.db）。")
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "restore.db")
        with open(p, "wb") as f:
            f.write(data)
        try:
            c = sqlite3.connect(p)
            tables = {r[0] for r in c.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            ok = c.execute("PRAGMA integrity_check").fetchone()[0] == "ok"
            c.close()
        except sqlite3.Error as e:
            raise ValueError("備份檔已損毀或格式不正確。") from e
        if not ok or not {"sources", "chunks", "notes", "questions"} <= tables:
            raise ValueError("這份檔案不是 Note & Quiz 的備份，或已損毀。")
        if store.memory_only:
            raise ValueError("目前資料庫無法寫入磁碟，不能還原。")
        store.db.close()
        shutil.copyfile(p, target_path)



# ======================================================================
# Streamlit 介面
st.set_page_config(page_title="Note & Quiz｜筆記與測驗", page_icon="📚", layout="wide")

SINGLE_USER = _secret("SINGLE_USER").lower() in ("1", "true", "yes")
DATA_DIR = _secret("NOTE_QUIZ_DATA") or os.path.join(os.path.expanduser("~"), ".note_quiz")


def password_gate():
    """（選用）在 secrets 設定 APP_PASSWORD，就只有知道密碼的人能進站"""
    pw = _secret("APP_PASSWORD")
    if not pw or st.session_state.get("authed"):
        return
    st.title("📚 Note & Quiz")
    entered = st.text_input("請輸入網站密碼", type="password")
    if entered:
        if hmac.compare_digest(entered.encode("utf-8"), pw.encode("utf-8")):
            st.session_state.authed = True
            st.rerun()
        st.error("密碼不正確。")
    st.stop()


def workspace_path():
    """每個『工作區代碼』有自己獨立的資料庫，不同人的筆記不會混在一起。"""
    if SINGLE_USER:
        return os.path.join(os.path.expanduser("~"), "note_quiz.db"), "本機單人模式"
    code = (st.session_state.get("ws") or st.query_params.get("ws") or "").strip()
    if len(code) < 6 or not re.fullmatch(r"[\w\-一-鿿]+", code):
        st.title("📚 Note & Quiz")
        st.write("歡迎！請先輸入一組你專屬的**工作區代碼**。你的資料（資料來源、筆記、題目、作答紀錄）只會存在這組代碼底下；"
                 "之後輸入同一組代碼就能回到自己的資料。")
        st.caption("代碼至少 6 個字元（英文、數字、中文、- 或 _）。知道代碼的人就能看到你的資料，所以請不要用太好猜的字。")
        st.text_input("工作區代碼", key="ws_input", placeholder="例如：gold-fox-2931")
        c1, c2, _ = st.columns([1, 1, 3])
        c2.button("🎲 幫我產生一組", on_click=lambda: st.session_state.update(ws_input=pysecrets.token_urlsafe(6)))
        if c1.button("進入", type="primary"):
            val = (st.session_state.get("ws_input") or "").strip()
            if len(val) < 6 or not re.fullmatch(r"[\w\-一-鿿]+", val):
                st.error("代碼至少 6 個字元，且只能用英文、數字、中文、- 或 _。")
            else:
                st.session_state.ws = val
                st.query_params["ws"] = val
                st.rerun()
        st.stop()
    st.session_state.ws = code
    os.makedirs(DATA_DIR, exist_ok=True)
    return os.path.join(DATA_DIR, "ws_" + hashlib.sha256(code.encode("utf-8")).hexdigest()[:16] + ".db"), code


def get_store(path):
    cur = st.session_state.get("_store")
    if cur is None or cur[0] != path:
        if cur:
            try:
                cur[1].db.close()
            except sqlite3.Error:
                pass
        st.session_state["_store"] = (path, Store(path))
    return st.session_state["_store"][1]


password_gate()
DB_FILE, WS_NAME = workspace_path()
store = get_store(DB_FILE)


def course_options():
    return {r["course_name"]: int(r["course_id"]) for r in store.courses()}


def list_sources(course_id=None):
    sql = """SELECT s.source_id,s.name,s.kind,s.added,s.course_id,COUNT(c.chunk_id) AS chunk_count
             FROM sources s LEFT JOIN chunks c ON c.source_id=s.source_id"""
    args = ()
    if course_id is not None:
        sql += " WHERE s.course_id=?"
        args = (int(course_id),)
    return store.db.execute(sql + " GROUP BY s.source_id ORDER BY s.source_id DESC", args).fetchall()


def list_notes(course_id=None, status=None):
    sql = Store.NOTE_SQL
    clauses, args = [], []
    if course_id is not None:
        clauses.append("n.course_id=?")
        args.append(int(course_id))
    if status and status != "全部":
        clauses.append("n.status=?")
        args.append(status)
    if clauses:
        sql += " WHERE " + " AND ".join(clauses)
    return store.db.execute(sql + " ORDER BY n.note_id DESC", args).fetchall()


def ai_sidebar():
    """AI 設定放在側邊欄：預設用雲端 AI（Claude 或 OpenAI）"""
    keys0 = {p: owner_key(p) for p in ("claude", "openai")}
    default_p = "claude" if keys0["claude"] else ("openai" if keys0["openai"] else "claude")
    ready = any(keys0.values()) or bool((st.session_state.get("user_claude_key") or st.session_state.get("user_openai_key") or "").strip())
    with st.sidebar.expander("🤖 AI 設定", expanded=not ready):
        st.selectbox("AI 服務", list(PROVIDERS), index=list(PROVIDERS).index(default_p),
                     format_func=PROVIDERS.get, key="ai_provider",
                     help="用於：手寫／掃描辨識、生成筆記、出題、修正逐字稿、翻譯。")
        prov = st.session_state.get("ai_provider", default_p)
        if prov == "claude":
            st.text_input("Claude 模型", DEFAULT_MODELS["claude"], key="claude_model")
        elif prov == "openai":
            st.text_input("OpenAI 模型", DEFAULT_MODELS["openai"], key="openai_model")
        else:
            st.text_input("Ollama 文字模型", DEFAULT_MODELS["ollama"], key="ollama_model")
            st.text_input("Ollama 視覺模型", DEFAULT_OLLAMA_VISION, key="ollama_vision")
        st.text_input("Claude API 金鑰（選填）", type="password", key="user_claude_key",
                      placeholder="sk-ant-…" if not keys0["claude"] else "站長已提供，可不填")
        st.text_input("OpenAI API 金鑰（選填）", type="password", key="user_openai_key",
                      placeholder="sk-…" if not keys0["openai"] else "站長已提供，可不填")
        st.selectbox("語音轉文字", list(STT_PROVIDERS), format_func=STT_PROVIDERS.get, key="stt_provider",
                     help="Claude 目前不能直接聽錄音，所以錄音轉文字預設用 OpenAI。")
        if st.session_state.get("stt_provider", "openai") == "openai":
            st.text_input("語音轉文字模型", DEFAULT_STT_MODEL, key="stt_model",
                          help="whisper-1 會回傳每句話的時間；若換成沒有時間戳記的模型，時間會依字數估算。")
        st.caption("🔒 你填的金鑰只留在這次連線的記憶體，不會寫進資料庫，關掉網頁就消失。"
                   "沒填的話會使用站長提供的金鑰（有次數上限）。")
    cfg = current_cfg()
    ok_text = provider_ready(cfg)
    ok_stt = cfg["stt"] == "local" or bool(cfg["keys"]["openai"][0])
    st.sidebar.caption(f"{'✅' if ok_text else '⚠️'} 筆記／題目／手寫辨識／翻譯：{PROVIDERS[cfg['provider']].split('（')[0]}"
                       + ("" if ok_text else "（尚未設定金鑰，會改用離線功能）"))
    st.sidebar.caption(f"{'✅' if ok_stt else '⚠️'} 錄音轉文字：{'本機' if cfg['stt'] == 'local' else 'OpenAI'}"
                       + ("" if ok_stt else "（需要 OpenAI 金鑰）"))
    if any(v[1] for v in cfg["keys"].values()):
        st.sidebar.caption(f"站長金鑰已用 {cfg['counter']['n']}/{cfg['cap']} 次")


def sidebar():
    st.sidebar.title("📚 Note & Quiz")
    st.sidebar.caption("課程分類・資料整理・動態筆記・測驗")
    if not SINGLE_USER:
        st.sidebar.caption(f"工作區：`{WS_NAME}`")
        if st.sidebar.button("切換工作區"):
            st.session_state.pop("ws", None)
            st.session_state.pop("_store", None)
            st.query_params.clear()
            st.rerun()
    ai_sidebar()
    courses = course_options()
    selected = st.sidebar.selectbox("目前課程", list(courses), key="selected_course")
    with st.sidebar.expander("管理課程"):
        name = st.text_input("新增課程名稱", key="new_course_name")
        if st.button("＋ 建立課程"):
            try:
                store.add_course(name)
                st.session_state.selected_course = name.strip()
                st.rerun()
            except Exception as e:
                st.error(str(e))
        renamed = st.text_input("重新命名目前課程", value=selected, key="rename_course_name")
        if st.button("儲存課程名稱"):
            try:
                store.rename_course(courses[selected], renamed)
                st.session_state.selected_course = renamed.strip()
                st.rerun()
            except Exception as e:
                st.error(str(e))
    st.sidebar.divider()
    st.sidebar.metric("本課程資料", len(list_sources(courses[selected])))
    st.sidebar.metric("本課程筆記", len(list_notes(courses[selected])))
    return courses[selected]


course_id = sidebar()
st.title("Note & Quiz")
st.caption("匯入課堂資料、生成可追溯筆記，並依學習狀態安排測驗。")


def show_translation(text, key, label, target="繁體中文"):
    """已有譯文就直接顯示；沒有就顯示翻譯按鈕（譯文會快取，不會重複花錢）"""
    cached = store.get_translations([_tkey(target, text)]).get(_tkey(target, text))
    if cached:
        st.markdown(f"**🌐 {target}翻譯**")
        st.markdown(cached)
        return
    if st.button(label, key=key):
        cfg = current_cfg()
        if not provider_ready(cfg):
            st.warning("翻譯需要 AI，請先在側邊欄「AI 設定」填入金鑰。")
            return
        try:
            with st.spinner("翻譯中…"):
                out, errs = translate_texts(store, [text], target)
            if not out[0]:
                st.error(errs[0] if errs else "翻譯失敗，請稍後再試。")
                return
        except Exception as e:
            st.error(str(e))
            return
        st.rerun()


tab_import, tab_notes, tab_quiz, tab_archive, tab_settings = st.tabs(
    ["📥 資料匯入", "📝 筆記", "🧠 測驗", "🗂️ 課程歸檔", "⚙️ 設定"])

# ---------------------------------------------------------------------- 資料匯入
with tab_import:
    st.subheader("匯入學習素材")
    st.info(f"本次匯入歸檔至：**{store.course_name(course_id)}**")
    cfg = current_cfg()
    ai_ok = provider_ready(cfg)
    files = st.file_uploader("選擇檔案（可多選）",
                             type=["txt", "md", "pdf", "png", "jpg", "jpeg", "bmp", "tif", "tiff", "webp",
                                   "mp3", "m4a", "wav", "flac", "ogg", "aac", "wma", "mp4"],
                             accept_multiple_files=True)
    c1, c2 = st.columns(2)
    vision = c1.checkbox("PDF 掃描／手寫頁與圖片用 AI 視覺辨識", value=True,
                         help="手寫字用雲端 AI 辨識最準；沒有金鑰時會改用 Tesseract（只適合印刷字）。")
    fix_audio = c2.checkbox("錄音轉文字後，用 AI 修正錯字與專有名詞", value=True,
                            help="只修正、不摘要；修正前的原始逐字稿會保留，可在下方資料列表查看。")
    if (vision or fix_audio) and not ai_ok:
        st.warning("尚未設定 AI 金鑰：手寫辨識會改用 Tesseract，逐字稿不會被修正。請到側邊欄「AI 設定」填入金鑰。")
    hint = st.text_input("科目／專有名詞提示（選填，可提高語音辨識與修正的準確度）",
                         placeholder="例如：刑法總則、構成要件該當性、違法性、有責性")
    whisper_lang = st.selectbox("錄音語言", list(WHISPER_LANGS), index=0)
    whisper_model, whisper_py = "small", ""
    if cfg["stt"] == "local":
        whisper_model = st.selectbox("本機 Whisper 模型", WHISPER_SIZES, index=2)
        whisper_py = st.text_input("faster-whisper 所在 Python 路徑（可留空自動尋找）")
    if st.button("開始匯入", type="primary", disabled=not files):
        bar, status = st.progress(0), st.empty()
        successes, errors = 0, []
        for i, upload in enumerate(files, 1):
            status.write(f"處理中：{upload.name}（{i}/{len(files)}）")
            temp_path = None
            try:
                if store.source_exists(upload.name, "錄音") or store.source_exists(upload.name, "PDF") \
                        or store.source_exists(upload.name, "圖片") or store.source_exists(upload.name, "文字檔"):
                    raise ValueError("同名資料已存在，略過。")
                with tempfile.NamedTemporaryFile(delete=False, suffix=os.path.splitext(upload.name)[1]) as tmp:
                    tmp.write(upload.getvalue())
                    temp_path = tmp.name
                warns = []
                kind, blocks = read_file(
                    temp_path, bool(vision and ai_ok), "", whisper_model, WHISPER_LANGS[whisper_lang],
                    progress=lambda p, n=upload.name: status.write(f"{n}：語音轉文字 {p}%"),
                    whisper_py=whisper_py, warn=warns.append, hint=hint)
                errors += [f"{upload.name}：{w}" for w in warns]
                raw_text = ""
                if kind == "錄音" and fix_audio and ai_ok:
                    raw_text = "\n\n".join(f"【{loc}】\n{t}" for t, loc in blocks)
                    status.write(f"{upload.name}：AI 修正逐字稿中…")
                    blocks, errs = ai_correct_blocks(blocks, hint,
                                                     progress=lambda d, t, n=upload.name: status.write(f"{n}：AI 修正逐字稿 {d}/{t}"))
                    errors += [f"{upload.name}：部分段落未能修正（{e}）" for e in errs]
                chunks = make_chunks(blocks)
                if not chunks:
                    raise ValueError("內容太短，沒有可用文字區塊。")
                if store.source_exists(upload.name, kind):
                    errors.append(f"{upload.name}：同名同類型資料已存在，略過。")
                else:
                    sid = store.add_source(upload.name, kind, chunks, course_id)
                    if raw_text:
                        store.set_raw(sid, raw_text)
                    successes += 1
            except Exception as e:
                errors.append(f"{upload.name}：{e}")
            finally:
                if temp_path and os.path.exists(temp_path):
                    os.remove(temp_path)
            bar.progress(i / len(files))
        st.session_state["import_msgs"] = (successes, errors)
        st.rerun()
    if "import_msgs" in st.session_state:
        ok_n, errs = st.session_state.pop("import_msgs")
        st.success(f"成功匯入 {ok_n} 份資料。")
        for error in errs:
            st.warning(error)

    st.markdown("#### 從網頁匯入")
    url = st.text_input("網址", placeholder="https://example.com")
    if st.button("抓取網頁"):
        try:
            target = url.strip()
            if target and "://" not in target:
                target = "https://" + target
            title, blocks = fetch_page(target)
            chunks = make_chunks(blocks)
            if not chunks:
                raise ValueError("網頁沒有足夠文字。")
            store.add_source(title[:60], "網頁", chunks, course_id)
            st.success(f"已匯入：{title}")
            st.rerun()
        except Exception as e:
            st.error(str(e))

    st.markdown("#### 本課程已匯入資料")
    for src in list_sources(course_id):
        with st.expander(f"📄 {src['name']}｜{src['kind']}｜{src['chunk_count']} 個區塊"):
            st.caption(f"匯入時間：{src['added']}")
            sid = int(src["source_id"])
            raw = store.get_raw(sid)
            if raw and st.checkbox("查看修正前的原始逐字稿", key=f"raw_{sid}"):
                st.text_area("原始逐字稿（AI 修正前）", raw, height=240, key=f"rawtxt_{sid}")
            rows = store.chunk_rows([sid])
            sample = " ".join(r[4] for r in rows[:6])
            if rows and is_english(sample):
                st.caption("這份資料看起來是英文。")
                if st.button("🌐 翻譯整份資料為繁體中文", key=f"tr_src_{sid}"):
                    if not provider_ready(current_cfg()):
                        st.warning("翻譯需要 AI，請先在側邊欄「AI 設定」填入金鑰。")
                    else:
                        bar2 = st.progress(0)
                        try:
                            _out, errs = translate_texts(store, [r[4] for r in rows], "繁體中文",
                                                         progress=lambda d, t: bar2.progress(d / t))
                            for e in errs:
                                st.warning(e)
                            st.rerun()
                        except Exception as e:
                            st.error(str(e))
                tr = store.get_translations([_tkey("繁體中文", r[4]) for r in rows])
                if tr:
                    md = "\n\n".join(f"### {r[3]}\n\n{tr.get(_tkey('繁體中文', r[4]), '（尚未翻譯）')}\n\n> 原文：{r[4]}" for r in rows)
                    st.download_button("下載中英對照 Markdown", md, f"{src['name']}_translation.md",
                                       "text/markdown", key=f"dl_tr_{sid}")
            if st.button("刪除資料及其衍生筆記／題目", key=f"delete_source_{sid}"):
                store.delete_source(sid)
                st.rerun()

# ---------------------------------------------------------------------- 筆記
with tab_notes:
    st.subheader("生成與管理筆記")
    sources = list_sources(course_id)
    cfg = current_cfg()
    ai_ok = provider_ready(cfg)
    if sources:
        labels = {f"{x['name']}（{x['kind']}）｜{x['chunk_count']} 區塊": int(x["source_id"]) for x in sources}
        selected = st.multiselect("選擇生成範圍", list(labels), default=list(labels))
        use_ai = st.checkbox(f"使用 AI 生成筆記（{PROVIDERS[cfg['provider']].split('（')[0]}）", value=ai_ok,
                             disabled=not ai_ok, help="取消勾選會改用離線摘要（品質較差、不需要金鑰）。")
        if not ai_ok:
            st.caption("尚未設定 AI 金鑰，目前只能用離線摘要。請到側邊欄「AI 設定」填入金鑰。")
        mode = st.radio("生成方式", ["只生成尚未整理的區塊", "重新生成所選資料（會取代舊筆記、題目及作答紀錄）"])
        if st.button("✨ 生成筆記", type="primary"):
            ids = [labels[x] for x in selected]
            rows = store.chunk_rows(ids, only_new=mode.startswith("只生成"))
            if not rows:
                st.warning("沒有可生成的資料區塊。")
            else:
                bar, status = st.progress(0), st.empty()
                freq = term_freq(store.chunk_texts())
                outlines = {r[1]: build_outline(store.locations(r[1])) for r in rows}
                errors, llm_ok = [], bool(use_ai and ai_ok)
                if llm_ok and cfg["provider"] == "ollama":
                    try:
                        installed = ollama_models()
                        if not model_installed(cfg["ollama_model"], installed):
                            raise RuntimeError(f"模型尚未安裝：{cfg['ollama_model']}；已安裝：{', '.join(installed) or '無'}")
                    except Exception as e:
                        llm_ok = False
                        errors.append(str(e))

                def make_note(row):
                    cid, sid, sname, loc, content = row
                    path = loc.split(LOC_SEP, 1)[1] if LOC_SEP in loc else ""
                    return ai_note(content, sname, path, outlines.get(sid, ""))

                ai_results = [None] * len(rows)
                if llm_ok:
                    outs = parallel_map(make_note, rows,
                                        progress=lambda d, t: (bar.progress(d / t * 0.9), status.write(f"AI 生成筆記 {d}/{t}")))
                    for k, (ok, v) in enumerate(outs):
                        if ok:
                            ai_results[k] = v
                        elif str(v) not in errors:
                            errors.append(str(v))
                output, by_source, llm_count = [], {}, 0
                for k, (cid, sid, sname, loc, content) in enumerate(rows):
                    path = loc.split(LOC_SEP, 1)[1] if LOC_SEP in loc else ""
                    heading = path.split(PATH_SEP)[-1] if path else None
                    result = ai_results[k]
                    if result:
                        llm_count += 1
                    else:
                        result = summarize(content, freq, heading)
                    if result:
                        output.append((cid, result[0], result[1]))
                        by_source.setdefault(sid, []).append((cid, sname, path, result))
                overview = []
                if llm_count:
                    todo = [(sid, items) for sid, items in by_source.items() if len(items) >= 3]
                    status.write("AI 生成全文總覽…")
                    outs = parallel_map(
                        lambda a: ai_overview(a[1][0][1], outlines.get(a[0], ""), [(p, r[0], r[1]) for _, _, p, r in a[1]]),
                        todo)
                    for (sid, items), (ok, v) in zip(todo, outs):
                        if ok and v:
                            overview.append((items[0][0], v[0], v[1]))
                bar.progress(1.0)
                if output:
                    if mode.startswith("重新"):
                        store.replace_notes(ids, overview + output)
                    else:
                        store.add_notes(overview + output)
                    st.session_state["gen_msg"] = (f"完成：{len(output)} 則段落筆記（AI {llm_count}、離線 {len(output) - llm_count}）、"
                                                   f"{len(overview)} 則全文總覽。", errors[:3])
                    st.rerun()
                else:
                    st.warning("資料內容太短，無法生成筆記。")
    else:
        st.info("請先匯入資料。")
    if "gen_msg" in st.session_state:
        msg, errs = st.session_state.pop("gen_msg")
        st.success(msg)
        for e in errs:
            st.warning(f"AI 生成提醒：{e}")

    st.divider()
    status_filter = st.selectbox("學習狀態", ["全部"] + STATUS_ORDER)
    notes = list_notes(course_id, status_filter)
    if notes:
        mapping = {f"#{n['note_id']}｜{n['heading']}｜{n['status']}": int(n["note_id"]) for n in notes}
        selected_note = st.selectbox("筆記列表", list(mapping))
        note = store.note(mapping[selected_note])
        left, right = st.columns([3, 1])
        with left:
            st.markdown(f"### {note['heading']}")
            st.caption(f"{note['status']}｜來源：{note['src_name']}｜位置：{note['location']}")
            st.markdown(note["content"])
            if is_english(note["content"]):
                show_translation(note["content"], f"tr_note_{note['note_id']}", "🌐 翻譯這則筆記為繁體中文")
        with right:
            st.metric("關聯來源", len(store.note_sources(note["note_id"])))
            if st.button("編輯筆記"):
                st.session_state.edit_note_id = int(note["note_id"])
            if st.button("查看原始來源"):
                st.session_state.source_note_id = int(note["note_id"])
            if st.button("新增非選題"):
                st.session_state.new_question_note_id = int(note["note_id"])
            course_map = course_options()
            dest = st.selectbox("移至課程", list(course_map), key=f"note_dest_{note['note_id']}")
            if st.button("移動筆記及題目"):
                store.assign_note_course(note["note_id"], course_map[dest])
                st.rerun()
        if st.session_state.get("edit_note_id") == int(note["note_id"]):
            with st.form("note_edit_form"):
                h = st.text_input("標題", note["heading"])
                c = st.text_area("內容（Markdown）", note["content"], height=300)
                if st.form_submit_button("儲存"):
                    if h.strip() and c.strip():
                        store.update_note(note["note_id"], h.strip(), c.strip())
                        del st.session_state["edit_note_id"]
                        st.rerun()
                    else:
                        st.error("標題與內容不可空白。")
        if st.session_state.get("source_note_id") == int(note["note_id"]):
            st.markdown("#### 來源對照")
            for item in store.note_sources(note["note_id"]):
                with st.expander(f"{item['name']}｜{item['location']}"):
                    st.text(item["text"])
                    if is_english(item["text"]):
                        show_translation(item["text"], f"tr_src_{note['note_id']}_{item['chunk_id']}", "🌐 翻譯這段原文")
        if st.session_state.get("new_question_note_id") == int(note["note_id"]):
            with st.form("new_written_question"):
                prompt = st.text_area("題目")
                answer = st.text_area("參考答案")
                rubric = st.text_area("評分指引")
                if st.form_submit_button("儲存題目"):
                    if prompt.strip() and answer.strip():
                        store.add_question(note["note_id"], {"prompt": prompt, "options": [], "answer": answer,
                                                             "explanation": rubric, "question_type": "非選題", "rubric": rubric})
                        del st.session_state["new_question_note_id"]
                        st.success("已新增題目。")
                        st.rerun()
                    else:
                        st.error("題目與答案不可空白。")
    else:
        st.info("目前沒有符合條件的筆記。")

    with st.expander("🌐 翻譯工具（貼上任何文字）"):
        direction = st.radio("方向", ["英文 → 繁體中文", "中文 → English"], horizontal=True)
        src_text = st.text_area("要翻譯的文字", height=160, key="free_translate_text")
        if st.button("翻譯", key="free_translate_btn", disabled=not src_text.strip()):
            if not provider_ready(current_cfg()):
                st.warning("翻譯需要 AI，請先在側邊欄「AI 設定」填入金鑰。")
            else:
                try:
                    with st.spinner("翻譯中…"):
                        out, errs = translate_texts(store, [src_text.strip()],
                                                    "繁體中文" if direction.startswith("英文") else "English")
                    st.markdown(out[0] or ("翻譯失敗：" + "；".join(errs)))
                except Exception as e:
                    st.error(str(e))

# ---------------------------------------------------------------------- 測驗
def unit_of(n, depth):
    sec = section_of(n["location"], depth)
    return f"{n['src_name']}｜{sec}" if sec else f"{n['src_name']}｜（整份資料）"


def build_quiz(cands, count, qmode, regenerate, use_ai, status):
    """依序處理候選筆記：已有題目就沿用，沒有就請 AI 出（失敗改用離線規則）"""
    freq = term_freq(store.chunk_texts())
    pool = [t for t, c in freq.most_common(80) if c >= 2]
    items, pos, errors, ai_n = [], 0, [], 0
    while len(items) < count and pos < len(cands):
        batch = cands[pos:pos + (count - len(items))]
        base, pos = pos, pos + len(batch)
        plan = []
        for k, n in enumerate(batch):
            desired = ("選擇題" if (base + k) % 2 == 0 else "非選題") if qmode == "混合出題" else qmode
            old = [] if regenerate else store.questions_of(n["note_id"])
            q = next((x for x in old if (x["question_type"] if "question_type" in x.keys() else "選擇題") == desired), None)
            if q is not None:
                items.append((int(n["note_id"]), int(q["question_id"])))
            else:
                plan.append((int(n["note_id"]), n["heading"], strip_md(n["content"]), n["content"], n["src_text"], desired))
        if not plan:
            continue
        results = [None] * len(plan)
        if use_ai:
            outs = parallel_map(lambda p: ai_make_question(p[1], p[2], p[5], p[4]), plan,
                                progress=lambda d, t: status.write(f"AI 出題中… {d}/{t}"))
            for k, (ok, v) in enumerate(outs):
                if ok and v:
                    results[k] = v
                    ai_n += 1
                elif not ok and str(v) not in errors:
                    errors.append(str(v))
        for (nid, heading, plain, content, _src, desired), data in zip(plan, results):
            if data is None:
                data = make_question(plain, freq, pool) if desired == "選擇題" else make_written_question(heading, content)
                if data:
                    data["question_type"] = desired
            if data:
                store.add_question(nid, data)
                items.append((nid, int(store.questions_of(nid)[-1]["question_id"])))
    return items, errors, ai_n


with tab_quiz:
    st.subheader("測驗")
    notes = list_notes(course_id)
    cfg = current_cfg()
    ai_ok = provider_ready(cfg)
    qnotes = sorted([n for n in notes if not n["heading"].startswith(OVERVIEW_TAG)], key=lambda r: r["note_id"])
    if qnotes:
        st.markdown("##### 1. 選擇要測驗的單元")
        unit_mode = st.radio("單元切分方式", ["依章（第 1 層標題）", "依節（第 1～2 層標題）"], horizontal=True,
                             help="單元來自資料裡的標題層級（PDF 目錄、章節標題）。沒有標題的資料（例如錄音）會算成一個「整份資料」單元。")
        depth = 1 if unit_mode.startswith("依章") else 2
        units = {}
        for n in qnotes:
            units.setdefault(unit_of(n, depth), []).append(n)
        unit_labels = {f"{u}（{len(v)} 則筆記）": u for u, v in units.items()}
        chosen = st.multiselect("單元（可複選，預設全選）", list(unit_labels), default=list(unit_labels))
        chosen_units = {unit_labels[x] for x in chosen}
        pool_notes = [n for n in qnotes if unit_of(n, depth) in chosen_units]
        st.caption("目前選到：" + (f"{len(chosen_units)} 個單元、{len(pool_notes)} 則筆記" if pool_notes else "尚未選擇單元"))
        with st.expander("進階：只測特定筆記（不選＝所選單元的全部筆記）"):
            pick_labels = {f"#{n['note_id']}｜{n['heading']}｜{n['status']}": int(n["note_id"]) for n in pool_notes}
            picked = st.multiselect("指定筆記", list(pick_labels))
        if picked:
            pool_notes = [n for n in pool_notes if int(n["note_id"]) in {pick_labels[x] for x in picked}]

        st.markdown("##### 2. 設定題目")
        c1, c2, c3 = st.columns(3)
        count = c1.number_input("題數", 1, 50, 5)
        qmode = c2.selectbox("題型", QUIZ_TYPES)
        scope = c3.selectbox("範圍", ["優先練習（需加強／待確認／未練習）", "全部筆記"])
        use_ai_q = st.checkbox(f"用 AI（{PROVIDERS[cfg['provider']].split('（')[0]}）出題", value=ai_ok, disabled=not ai_ok,
                               help="取消勾選會改用離線規則（把重點詞挖空，題目較單調）。")
        regenerate = st.checkbox("忽略已存的題目，重新出新題", value=False)
        if st.button("開始測驗", type="primary", disabled=not pool_notes):
            cands = list(pool_notes) if scope.startswith("全部") else \
                ([n for n in pool_notes if n["status"] != "已掌握"] or list(pool_notes))
            random.shuffle(cands)
            status = st.empty()
            with st.spinner("準備題目中…"):
                items, errs, ai_n = build_quiz(cands, int(count), qmode, regenerate, bool(use_ai_q and ai_ok), status)
            status.empty()
            if not items:
                st.error("無法產生題目，請換個單元或先確認筆記內容。" + (f"（{errs[0]}）" if errs else ""))
            else:
                if errs:
                    st.warning(f"AI 出題有 {len(errs)} 種錯誤，已改用離線規則補上：{errs[0]}")
                st.session_state.quiz_items = items
                st.session_state.quiz_index = 0
                st.session_state.quiz_score = 0
                st.session_state.quiz_submitted = False
                st.rerun()
        items = st.session_state.get("quiz_items", [])
        qi = st.session_state.get("quiz_index", 0)
        if items and qi < len(items):
            st.divider()
            nid, qid = items[qi]
            n = store.note(nid)
            q = store.db.execute("SELECT * FROM questions WHERE question_id=?", (qid,)).fetchone()
            kind = q["question_type"] if "question_type" in q.keys() else "選擇題"
            st.progress((qi + 1) / len(items), text=f"第 {qi + 1}/{len(items)} 題｜{kind}")
            st.markdown(f"**{q['prompt']}**")
            options = json.loads(q["options"] or "[]")
            q_en = is_english(q["prompt"] + " " + " ".join(options))
            if q_en:
                show_translation(q["prompt"] + ("\n\n" + "\n".join(f"- {o}" for o in options) if options else ""),
                                 f"tr_q_{qid}", "🌐 翻譯題目")
            if kind == "選擇題":
                answer = st.radio("選擇答案", options, key=f"answer_{qid}")
            else:
                answer = st.text_area("作答", key=f"answer_{qid}")
            confidence = st.radio("信心程度", CONF_TEXT, horizontal=True, key=f"confidence_{qid}")
            if kind == "非選題":
                st.caption("非選題請先自行對照參考答案，再選擇是否達到要求。")
                self_grade = st.radio("自我評量", ["達到要求", "未達到要求"], key=f"self_grade_{qid}")
            else:
                self_grade = "達到要求"
            if not st.session_state.quiz_submitted:
                if st.button("送出答案", type="primary"):
                    if not (answer or "").strip():
                        st.warning("請先作答。")
                    else:
                        correct = (answer == q["answer"]) if kind == "選擇題" else self_grade == "達到要求"
                        conf = CONF_TEXT.index(confidence)
                        status_new = "需加強" if not correct else ("已掌握" if conf == 0 else "待確認")
                        store.add_attempt(qid, nid, answer, correct, conf, status_new)
                        st.session_state.quiz_submitted = True
                        st.session_state.quiz_correct = correct
                        st.session_state.quiz_score += int(correct)
                        st.rerun()
            else:
                if st.session_state.quiz_correct:
                    st.success("答對／自評達標。")
                else:
                    st.error(f"答錯／自評未達標。參考答案：{q['answer']}")
                st.markdown("**解析／原文**")
                st.write(q["explanation"])
                if q_en and (q["explanation"] or "").strip():
                    show_translation(q["explanation"] + (f"\n\n參考答案：{q['answer']}" if kind != "選擇題" else ""),
                                     f"tr_exp_{qid}", "🌐 翻譯解析")
                st.caption(f"來源：{n['src_name']}｜{n['location']}")
                if st.button("下一題" if qi + 1 < len(items) else "完成測驗"):
                    if qi + 1 < len(items):
                        st.session_state.quiz_index += 1
                        st.session_state.quiz_submitted = False
                        st.rerun()
                    else:
                        st.session_state["quiz_done"] = f"測驗完成：答對 {st.session_state.quiz_score}/{len(items)} 題。"
                        st.session_state.quiz_items = []
                        st.rerun()
        if "quiz_done" in st.session_state:
            st.success(st.session_state.pop("quiz_done"))
    else:
        st.info("本課程尚無筆記，請先生成筆記。")

    st.markdown("#### 本課程題目庫")
    for n in list_notes(course_id):
        questions = store.questions_of(n["note_id"])
        if questions:
            with st.expander(f"{n['heading']}｜{len(questions)} 題"):
                for q in questions:
                    st.write(q["prompt"])
                    st.caption("參考答案：" + (q["answer"] or "").replace("\n", " "))
                    if q["explanation"]:
                        st.caption("解析：" + q["explanation"].replace("\n", " "))
                    st.divider()

# ---------------------------------------------------------------------- 課程歸檔
with tab_archive:
    st.subheader("課程歸檔管理")
    st.caption("將資料來源移至其他課程時，該來源衍生的筆記與題目會同步更新課程。")
    courses = course_options()
    for src in list_sources(None):
        c1, c2, c3 = st.columns([3, 2, 1])
        c1.write(f"📄 {src['name']}（{src['kind']}）")
        c1.caption(f"{src['chunk_count']} 個來源區塊｜目前：{store.course_name(src['course_id'])}")
        cur_name = store.course_name(src["course_id"])
        dest = c2.selectbox("歸檔課程", list(courses), index=list(courses).index(cur_name) if cur_name in courses else 0,
                            key=f"archive_{src['source_id']}")
        if c3.button("更新", key=f"archive_btn_{src['source_id']}"):
            store.assign_source_course(src["source_id"], courses[dest])
            st.rerun()
    st.divider()
    summary = []
    for name, cid in courses.items():
        summary.append({"課程": name,
                        "資料": store.db.execute("SELECT COUNT(*) FROM sources WHERE course_id=?", (cid,)).fetchone()[0],
                        "筆記": store.db.execute("SELECT COUNT(*) FROM notes WHERE course_id=?", (cid,)).fetchone()[0],
                        "題目": store.db.execute("SELECT COUNT(*) FROM questions WHERE course_id=?", (cid,)).fetchone()[0]})
    st.dataframe(summary, hide_index=True)

# ---------------------------------------------------------------------- 設定
with tab_settings:
    st.subheader("AI 與匯出設定")
    if st.button("🔌 測試目前的 AI 連線"):
        try:
            with st.spinner("連線中…"):
                reply = llm_text("請只回覆兩個字母：OK", 100)
            st.success(f"連線成功（{PROVIDERS[current_cfg()['provider']].split('（')[0]}）。回覆：{reply[:40]}")
        except Exception as e:
            st.error(str(e))
    if current_cfg()["provider"] == "ollama" and st.button("列出 Ollama 已安裝模型"):
        try:
            installed = ollama_models()
            st.success("已連線。已安裝模型：" + (", ".join(installed) if installed else "尚無模型"))
        except Exception as e:
            st.error(str(e))
    st.info("手寫 PDF／圖片預設用雲端 AI 視覺辨識；Tesseract 只在沒有金鑰時作為備案（適合印刷文字）。"
            "錄音轉文字預設用 OpenAI。")

    notes = list_notes(course_id)
    if notes:
        md = build_export_md(notes)
        st.download_button("匯出 Markdown", md, "note_quiz_notes.md", "text/markdown")
        st.download_button("匯出 HTML", md_to_html(md, "複習筆記"), "note_quiz_notes.html", "text/html")

    st.markdown("#### 資料備份與還原")
    if not SINGLE_USER:
        st.warning("免費主機的硬碟不是永久的：網站重新部署、閒置休眠或重啟後，資料可能消失。"
                   "請定期下載備份，需要時再還原。")
    try:
        st.download_button("⬇️ 下載整個工作區備份（.db）", db_backup_bytes(store),
                           f"note_quiz_backup_{datetime.now():%Y%m%d_%H%M}.db", "application/octet-stream")
    except Exception as e:
        st.error(f"無法建立備份：{e}")
    up = st.file_uploader("還原備份（會取代目前工作區的全部資料）", type=["db", "sqlite", "sqlite3"], key="restore_up")
    if up is not None and st.button("還原這份備份"):
        try:
            restore_db(store, DB_FILE, up.getvalue())
            st.session_state.pop("_store", None)
            st.session_state["restore_ok"] = True
            st.rerun()
        except Exception as e:
            st.error(str(e))
    if st.session_state.pop("restore_ok", False):
        st.success("已還原。")
    if not SINGLE_USER:
        st.markdown("#### 刪除這個工作區")
        if st.checkbox("我確定要永久刪除這個工作區的所有資料"):
            if st.button("刪除工作區"):
                try:
                    store.db.close()
                except sqlite3.Error:
                    pass
                for suffix in ("", ".pre_notequiz_upgrade.bak"):
                    try:
                        os.remove(DB_FILE + suffix)
                    except OSError:
                        pass
                for k in ("ws", "_store"):
                    st.session_state.pop(k, None)
                st.query_params.clear()
                st.rerun()

if store.memory_only:
    st.warning("資料庫無法寫入磁碟，目前資料只暫存於記憶體，關閉後會消失。")
