# Note & Quiz（雲端版）

你的 `note_quiz_streamlit.py`，改成可以架成「有連結就能開」的 Streamlit 網站，並預設使用雲端 AI。

## 這次改了什麼

| 需求 | 做法 |
|---|---|
| 1. 有連結就能開的網站 | 部署到 Streamlit Community Cloud（下面有步驟）。每個人輸入自己的「工作區代碼」，資料各存各的資料庫；可另外設網站密碼。 |
| 2. 手寫辨識、修正語音轉文字、生成筆記、出題預設用雲端 AI | 側邊欄「AI 設定」選 Claude 或 OpenAI（預設 Claude）。Ollama 仍保留，但只能在自己的電腦用。 |
| 3. 寫題目前選單元 | 測驗分頁新增「選擇要測驗的單元」：可依章／依節複選，也可以只挑特定筆記。 |
| 4. 英文資料翻譯 | 英文筆記、原文區塊、題目與解析旁有「🌐 翻譯」按鈕；整份英文資料可一次翻譯並下載中英對照；筆記分頁還有貼上文字的翻譯工具（英↔中）。譯文會快取，同一段不會重複花錢。 |

### 各功能用哪個 AI
- **手寫字／掃描頁／圖片辨識**：Claude 或 OpenAI 的視覺能力（只有「沒有文字層或文字層是亂碼」的 PDF 頁面才會呼叫 AI）。沒有金鑰時退回 Tesseract。
- **修正語音轉文字錯誤**：錄音轉完後，AI 只修錯字／同音字／專有名詞／簡轉繁，不摘要；修正前的原始逐字稿保留，可在「資料匯入 → 已匯入資料」查看。
- **生成筆記、全文總覽、出題**：同一個 AI；AI 失敗時自動退回原本的離線摘要／挖空題。
- **語音轉文字**：Claude 不能直接聽錄音，所以預設用 OpenAI（長錄音會用 ffmpeg 壓成低位元率並每 15 分鐘切一段，每段遠低於 25 MB 上限，時間標記會接起來）。想在自己電腦用 faster-whisper 也可以，在側邊欄切換。

## 部署到 Streamlit Community Cloud（免費）

1. 在 GitHub 建一個新 repository（可以是 private），把這個資料夾的內容上傳：
   `note_quiz_streamlit.py`、`requirements.txt`、`packages.txt`、`.streamlit/config.toml`、`.gitignore`（**不要**上傳 `secrets.toml`）。
2. 到 https://share.streamlit.io → New app → 選這個 repo，Main file path 填 `note_quiz_streamlit.py`。
3. Advanced settings → Secrets，貼上 `.streamlit/secrets.toml.example` 的內容，填入你的 API 金鑰。
4. Deploy。完成後會得到一個 `https://xxxx.streamlit.app` 網址，分享給別人即可。
   - 要讓「有連結的人」都能開：到 app 右上角 Share，把可見度設為 Public（不同方案的預設值可能不同，請以畫面為準）。
   - 想限制只有你和同學能進：在 Secrets 加 `APP_PASSWORD`。

### 重要提醒
- **資料不是永久的**：免費主機的硬碟會在重新部署、閒置休眠、重啟時清空。請用「設定 → 資料備份與還原」定期下載 `.db`，需要時再還原。想要永久保存，需要改接外部資料庫（例如 Supabase／Postgres），這是之後可以加的功能。
- **費用**：用站長金鑰時，所有人的 AI 費用算在你的帳上。程式內建每個連線 `MAX_AI_CALLS` 次上限（預設 300），也請在 Anthropic／OpenAI 後台設定每月花費上限。訪客填自己的金鑰則不受上限，也不會花你的錢。
- **隱私**：同一個工作區代碼的人看得到同一份資料；知道代碼＝能進。上傳的內容會送到 Anthropic／OpenAI 處理，請不要上傳不能外送的資料。
- **模型名稱**會更新：側邊欄的模型欄位可以直接改（預設 Claude `claude-sonnet-5-5`、OpenAI `gpt-5.6-terra`、語音轉文字 `whisper-1`）。如果出現「找不到模型」，到各家官方文件查最新名稱後貼進去即可。
- 免費主機記憶體約 1 GB：不要在雲端用 faster-whisper 或 Ollama。上傳上限設為 200 MB。

## 本機執行
```
pip install -r requirements.txt
streamlit run note_quiz_streamlit.py
```
本機自己用、不想輸入工作區代碼：設定環境變數或 secrets `SINGLE_USER=1`，資料會沿用原本的 `~/note_quiz.db`。

## 沒變／有微調的地方
- 資料表向下相容：舊的 `note_quiz.db` 可直接用，只多了 `translations`、`source_raw` 兩張表。
- 測驗的單元清單不含「【總覽】」那種全文總覽筆記（它不適合出題）。
- 題目庫原本有「展開裡面再展開」的寫法，Streamlit 不允許巢狀展開，已改成平鋪顯示。
- 網頁匯入加上防護：不能抓取本機或內網位址（網站公開後避免被拿來探測主機）。

## 已知限制
- 我在沙盒中用「假的 AI 伺服器」測試了流程（金鑰、重試、次數上限、JSON 出題、批次修正與翻譯、長錄音切段、工作區隔離、密碼、備份還原、單元篩選）；**還沒有用真的 Claude／OpenAI 金鑰連線測過**。第一次部署後請先按「設定 → 測試目前的 AI 連線」。
- 部分 OpenAI 語音模型不回傳時間戳記；遇到時程式會改用字數估算每句的時間（精度較低）。若你需要精準時間，保留 `whisper-1`。
