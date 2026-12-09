# 敵対的レビューレポート (`rykwfcyd-spec/pequalnp-proofs`)

- **レビュー実施日**: 2026-12-09 (JST)
- **対象リポジトリ**: `rykwfcyd-spec/pequalnp-proofs`（デフォルトブランチ: `main`、上流: `open-goat/pequalnp-proofs`）
- **対象コミット**: `03c4949` (`L-meta-17361 (#25867)`)
- **レビュー方針**: Lean 4 証明の健全性（`sorry`・カスタム公理・`unsafe`・`native_decide`・定義整合性）、チェッカー（`CheckLemma.lean` / `outside-guard.mjs` / `check-lean.mjs`）の堅牢性、CI/CD ワークフロー・サンドボックス隔離、ツールチェーン再現性、およびフォーク運用・ドキュメント整合性に対する批判的・防御的精査。

---

## 1. エグゼクティブサマリー

### 重要度別指摘件数
| 重要度 | 件数 |
|---|---:|
| **Critical** | 0 |
| **High** | 4 |
| **Medium** | 3 |
| **Low** | 1 |
| **合計** | **8** |

### 証明健全性に関する自動スキャン結果（ポジティブ確認事項）
`lean/PEqualNP/` 配下の全 **15,707** `.lean` ファイル（`Outside/` 14,410、`MetaComplexity/` 432、`Library/` 272、`Gct/` 224、`ProofComplexity/` 171、`Defs/` 86、`CircuitLowerBounds/` 70、`Search/` 41、`PEqualNP.lean` 1）に対し、コメント・文字列リテラルを除去した状態で静的スキャンを実施した結果、以下は **すべて 0 件** であることを確認した。
- `sorry` / `admit`: 0 件（※docstring 内の英単語 "admit" 等によるコメント内ヒットのみ 5 ファイル）
- `axiom` 宣言: 0 件（※コメント内ヒットのみ 6 ファイル）
- `unsafe` / `partial` / `opaque` / `@[implemented_by]` / `@[extern]`: 0 件
- `native_decide` / `bv_decide` / `ofReduceBool` / `ofReduceNat` / `import Lean`: 0 件

一方で、**運用の中心であるドキュメントと CI の乖離**、**フォーク環境での上流ハードコードによる誤 PR リスク**、**既存 Node テストスイートの失敗（2 件）**、**デフォルトビルド対象の範囲限定**、および **14,410 ファイル単一ディレクトリ配置によるスケーラビリティ限界** といった実務・運用上の重大な課題が確認された。

---

## 2. 指摘事項一覧

### [High-1] `CONTRIBUTING.md` / `advisory.yml` と実運用・ファイル命名規則の深刻な乖離
- **影響度**: High
- **該当箇所**:
  - `.github/workflows/advisory.yml` L8-12, L46-49
  - `CONTRIBUTING.md` L10-11, L71-72
  - `lean/PEqualNP/Outside/README.md` L3-4
  - 対比: `lean/PEqualNP/Outside/` 実体、`tools/pnp.sh` L337、`.github/scripts/outside-guard.mjs` L43-49
- **コード・構成根拠**:
  - `CONTRIBUTING.md` L71-72 は「1. A check runs on the pull request and prints a verdict. ... It is advisory.」と説明し、L10-11 は対象ファイルを `lean/PEqualNP/Outside/L_<gap>.lean` のみと記載している（`lean/PEqualNP/Outside/README.md` L3-4 も同様）。
  - しかし `.github/workflows/advisory.yml` は `pull_request` トリガーが削除され `workflow_dispatch` のみとなり、さらに最初のステップ（L46-49）で無条件に `exit 1` して停止する状態となっている。
  - また `lean/PEqualNP/Outside/` には `L_*`（11,096 件）以外に `R_meta_*`（2,960 件）や `V_meta_*`（354 件）が存在し、`tools/pnp.sh` L337 や `outside-guard.mjs` L43-49 も `R_<gap>_<n>.lean`・`V_<gap>__k<k>.lean` および `--cause raredx` を前提としているが、`CONTRIBUTING.md` には記載がない。
- **再現・破綻シナリオ**:
  1. 新規コントリビュータが `CONTRIBUTING.md` に従い PR を作成しても、期待した `advisory` チェックが一切走らずフィードバックが得られない。
  2. `R_`（reduction）や `V_`（value）ステップに関するルールが `CONTRIBUTING.md` に無いため、コントリビュータが命名規則・制約を誤認して `authoritative.yml` で弾かれる。
- **修正案**:
  1. `CONTRIBUTING.md` と `lean/PEqualNP/Outside/README.md` を更新し、`advisory.yml` が停止中であること（`authoritative.yml` のみが判定すること）および `R_<gap>_<n>.lean` / `V_<gap>__k<k>.lean` の規約を明記する。
  2. `advisory.yml` を再開しない方針であれば、無効化状態のワークフローファイルを削除またはアーカイブし、誤解を防ぐ。

---

### [High-2] フォーク環境における上流ハードコードと誤 PR・外部依存による運用破綻リスク
- **影響度**: High
- **該当箇所**:
  - `tools/pnp.sh` L56 (`DESK="https://pequalnp.com/desk"`), L63 (`UPSTREAM=open-goat/pequalnp-proofs`), L919 (`gh pr create --repo "$UPSTREAM" ...`)
  - `.github/workflows/authoritative.yml` L62 (`runs-on`), L79 (`ROW_URL: https://pequalnp-desk.pequalnp.workers.dev/desk/row?gap=`)
  - `.github/CODEOWNERS` L3-8 (`@brilliant-hq @LiorDagan`)
- **コード・構成根拠**:
  ```bash
  # tools/pnp.sh L63, L919
  UPSTREAM=open-goat/pequalnp-proofs
  ...
  gh pr create --repo "$UPSTREAM" --title "$id" --body "$body"
  ```
  `tools/pnp.sh` は `UPSTREAM` をハードコードしており、`submit` 実行時に `origin`（フォーク）へ push した上で、`open-goat/pequalnp-proofs` 宛てに PR を作成する。また `stop_check`（L105-115）も `open-goat/pequalnp-proofs` の `main` を直接参照する。さらに `.github/CODEOWNERS` は上流オーナー（`@brilliant-hq`, `@LiorDagan`）のみを指定している。
- **再現・破綻シナリオ**:
  1. フォーク（`rykwfcyd-spec/pequalnp-proofs`）上で検証・開発中に誤って `tools/pnp.sh submit` を実行すると、意図せず上流リポジトリへ PR が作成される。
  2. フォーク単体で `authoritative.yml` や `land-by-push.yml` をテストしようとしても、外部の Cloudflare Workers (`pequalnp-desk.pequalnp.workers.dev`)、上流専用カスタムランナー（`pnp-4core` 等）、リポジトリ変数（`CHECK_RUNNER`, `LAND_RESERVED_NAMES`）に依存しており、フォーク内で完結した検証ができない。
- **修正案**:
  1. `tools/pnp.sh` で `PNP_UPSTREAM` 等の明示的な環境変数オーバーライド、または「フォーク先ローカル運用モード（`origin` 宛て PR 作成）」をサポートし、デフォルトで上流へ PR を飛ばす前に確認・制御できるようにする。
  2. フォーク側のメンテナ運用を行う場合は `.github/CODEOWNERS` とワークフロー変数設定ドキュメントをフォーク向けに整備する。

---

### [High-3] `.github/scripts/land-by-push.test.mjs` のテスト失敗（2 件）とテスト環境の git 設定依存
- **影響度**: High
- **該当箇所**:
  - `.github/scripts/land-by-push.test.mjs` L12-14, L205-226
  - `.github/scripts/land-by-push.mjs` L265-270
- **コード・構成根拠**:
  本リポジトリで `node --test tools/*.test.mjs .github/scripts/*.test.mjs` を実行したところ、全 239 テスト中 **2 件が失敗**（236 pass, 2 fail, 1 skip）した。
  - Subtest 23 (`switch ON: a remote rejection while main moved is retried and lands; with main still it is a FAULT at once`):
    `Error: the push was refused by the remote and main did not move: nothing landed, nothing forced`
  - Subtest 24 (`switch ON: at most three retries of a remote rejection, then a FAULT; the kind line on EVERY such refusal`):
    `AssertionError: The input did not match the regular expression /refused by the remote 4 times while main moved/`
  原因は、`land-by-push.test.mjs` L12 が `GIT_CONFIG_GLOBAL: '/dev/null'` を設定してユーザー設定を遮断し、`g()` ヘルパー（L14）のみが `ID()` で `GIT_AUTHOR_NAME` / `GIT_COMMITTER_NAME` 等を渡している一方、L215 の `hookEvery`（および `hookOnce`）内の `pre-receive` フックが実行する `git commit -qam moved` には Author/Committer 情報が渡らないため、ローカル git 設定のない環境ではコミットが失敗し `main` が進まないことにある。
- **再現・破綻シナリオ**:
  クリーンな CI 環境やローカルコンテナで `node --test .github/scripts/land-by-push.test.mjs` を実行すると、テストコード側の環境依存バグにより必ず 2 件失敗し、マージ機構（`land-by-push.mjs`）のリトライロジックの回帰検証が機能しない。
- **修正案**:
  `land-by-push.test.mjs` の `world()` 内（L24 付近）でテスト用リポジトリの `.git/config` に `user.name` と `user.email` を設定するか、`hookOnce` / `hookEvery` 内の `git commit` 実行時に `GIT_AUTHOR_NAME` 等を明示的に渡す。

---

### [High-4] デフォルトビルド対象（`PEqualNP.lean`）が `Defs` のみに限定され、他の 15,600 超のモジュールがビルド検証対象外
- **影響度**: High
- **該当箇所**:
  - `lean/lakefile.toml` L2 (`defaultTargets = ["PEqualNP"]`)
  - `lean/PEqualNP.lean` L1-3 (`import PEqualNP.Defs` のみ)
- **コード・構成根拠**:
  ```lean
  -- lean/PEqualNP.lean
  -- Root import of the project. One line per module that the default build covers.
  import PEqualNP.Defs
  ```
  `PEqualNP.Defs` は 86 ファイルのみであり、`Library/`（272 ファイル）、`MetaComplexity/`（432）、`Gct/`（224）、`ProofComplexity/`（171）、`CircuitLowerBounds/`（70）、`Search/`（41）、`Outside/`（14,410）はデフォルトの `lake build` では一切ビルドされない。`.github/workflows/library-build.yml` の `full` モードでも `Outside/` は直近 50 件のサンプル再ビルド（L74: `SAMPLE: "50"`）にとどまる。
- **再現・破綻シナリオ**:
  1. 開発者がローカルで `cd lean && lake build` を実行して成功しても、`Library/` や `Outside/` の既存証明が定義変更等により壊れていることを検知できない。
  2. 数千件単位で蓄積された過去の `Outside/` 証明のうち、直近 50 件より古いものが将来的な内部ライブラリ変更でコンパイル不能になっても発見が遅れる。
- **修正案**:
  1. `README.md` に `lake build` が `PEqualNP.Defs` のみを対象とする仕様を明記し、個別ターゲット（例: `Library` 全般）のビルド用ルートモジュールまたは `lakefile.toml` のターゲットを追加する。
  2. 定期スケジュール CI で `Library/` および `Outside/` 全ファイルの段階的再ビルド検証を実施する。

---

### [Medium-1] `lean/PEqualNP/Outside/` の単一ディレクトリ肥大化（14,410 ファイル / 約 1.2GB）によるスケール限界
- **影響度**: Medium
- **該当箇所**:
  - `lean/PEqualNP/Outside/`（合計 14,410 `.lean` ファイル）
  - `.github/scripts/outside-guard.mjs` L121 (`if (tree?.truncated) refuse(...)`)
  - `tools/pnp.sh` L865 (`gh pr list --repo "$UPSTREAM" --state open --limit 1000 ...`)
- **コード・構成根拠**:
  `lean/PEqualNP/Outside/` 直下に 14,410 個のファイルがフラットに配置されており、`--depth 1` のクローンでも約 1.2GB のディスク容量を消費する。また `outside-guard.mjs` L121 は GitHub API の `git/trees?recursive=1` が `truncated: true` を返した場合に PR 受付を停止する（GitHub Tree API は 100,000 エントリまたは 7MB 超で truncate される）。さらに `tools/pnp.sh` L865 はオープン PR 取得上限が 1,000 件に固定されている（`authoritative.yml` L146 には過去にオープン PR 2,000 件超で破綻した経緯のコメントがある）。
- **再現・破綻シナリオ**:
  証明数・ファイル数の増加に伴い、(1) クローン・CI チェックアウトのタイムアウト増加、(2) GitHub Web UI（1,000 ファイル超過で一覧省略）や `git status` の劣化、(3) 将来的な GitHub Tree API の `truncated: true` 発生による新規 PR 審査の全面停止、が生じる。
- **修正案**:
  1. 新規ファイルについてはシリーズ別・連番帯別のサブディレクトリ（例: `Outside/L_meta/17xxx/`）へのシャーディング導入を検討する。
  2. `outside-guard.mjs` では `git/trees?recursive=1` 全体取得ではなく、対象ディレクトリのみの部分ツリー取得やローカル `git` 検証への切り替えを検討する。

---

### [Medium-2] `CheckLemma.lean` の TCB 境界（`Defs` に対する `loadExts := true` と未登録 `Defs.*` モジュールの扱い）
- **影響度**: Medium
- **該当箇所**:
  - `lean/CheckLemma.lean` L354-356 (`enableInitializersExecution`, `loadExts := true`)
  - `lean/CheckLemma.lean` L390-394 (`defsModules` への追加処理)
- **コード・構成根拠**:
  ```lean
  -- lean/CheckLemma.lean L354-356
  enableInitializersExecution
  let stmtEnv ← importModules #[{ module := statementLibrary }, { module := defsRoot }] {}
    (trustLevel := 0) (loadExts := true)
  ```
  `CheckLemma.lean` は外部証明モジュールを `loadExts := false` で読み込む一方、`PEqualNP.Defs` は `loadExts := true` かつ `enableInitializersExecution` 有効下で読み込むため、`PEqualNP.Defs` 全体が TCB（信頼計算基盤）としてコード実行権限を持つ。また、L390-394 では `PEqualNP.Defs.lean` が import していない `PEqualNP.Defs.*` サブモジュールが `Outside` から直接 import された場合、`defsModules` に追加されるが `defsConsts` ではなく通常の `consts` として `libEnv` 上でリプレイされる非対称な処理経路を通る。
- **再現・破綻シナリオ**:
  `PEqualNP.Defs` 配下に意図しない `initialize` やエラボレータ拡張が追加された場合、チェッカー自身のプロセス内で任意コードが実行され、検証の健全性が損なわれる。また `Defs.lean` に登録されていない `Defs.*` ファイルが存在すると、チェッカーの `DEFS` ハッシュ出力と `stmtEnv` の参照先がずれる。
- **修正案**:
  1. `.github/workflows/library-build.yml` の `full` モードにおいても、`Defs/` 配下のファイルに対して `initialize` / `run_cmd` / `elab` / `macro` 等を禁止する静的検査を適用する。
  2. `CheckLemma.lean` L390-394 で、`stmtModules` に含まれない `isDefs` モジュールを検出した場合は警告または `defs-root` として拒否する厳格化を行う。

---

### [Medium-3] `tools/pnp.sh` におけるクエリ文字列インジェクション不備・HTTPS 強制漏れ・禁止語マッチの過剰拒否
- **影響度**: Medium
- **該当箇所**:
  - `tools/pnp.sh` L923 (`release` サブコマンド)
  - `tools/pnp.sh` L428, L749, L759, L764, L769, L800, L808, L904, L920, L925 (`curl` 呼び出し)
  - `tools/pnp.sh` L355 (`FORB` 正規表現の `|sorry|`)
- **コード・構成根拠**:
  1. `release` サブコマンド（L923）は `reason=${3:?a reason}` と `$4` を形式チェック・URL エンコードせず `$DESK/release?$q` に直接連結している（`--level` や `--kind` のような正規表現検証が無い）。
  2. L89 (`still_open`) は `curl --proto '=https'` を指定しているが、他のすべての `curl` 呼び出し（`next`, `beat`, `answer`, `release`, `submit` 等）では `--proto '=https'` が省略されている。
  3. L355 の禁止語正規表現 `FORB` において、`admit` 等には前後境界 `B`/`A` が付いている一方、`|sorry|` には単語境界が付いていない（L840 の `grep -q 'sorry'` も同様）。
- **再現・破綻シナリオ**:
  - `tools/pnp.sh release L-meta-1 "other&admin=1"` のように特殊文字を含む引数を渡すとクエリパラメータが注入される。
  - 証明内の補題名や識別子に `no_sorry` や `sorry_free` といった文字列が含まれると、L355/L840 により誤って拒否される。
- **修正案**:
  1. `release` の `$3` を許可値（`hypothesis_too_weak|missing_lemma|statement_seems_false|does_not_elaborate|exhausted|out_of_time|other`）に制限し、`$4` を `^[0-9a-f]{64}$` で検証する。
  2. 全 `curl` 呼び出しに `--proto '=https'` を統一付与する。
  3. `FORB` の `sorry` に単語境界 `B + "sorry" + A` を適用し、L840 も `grep -Eq '\bsorry\b'` に変更する。

---

### [Low-1] テストスイートの統合ランナー不在とローカル検証環境の再現性制約
- **影響度**: Low
- **該当箇所**:
  - `tools/test_pnp_*.sh`（10 スクリプト）
  - `tools/check-lean-memory.test.mjs` L60 付近（`SKIP set PNP_WATCH_REAL=1`）
- **コード・構成根拠**:
  `tools/` 配下に 10 個のシェルスクリプトテスト（`test_pnp_guard.sh`, `test_pnp_cause.sh` 等）と複数の Node テスト（`*.test.mjs`）が混在しているが、ルートの `package.json` や `Makefile` のような統合テストランナー・CI での定期実行定義が存在しない。また `tools/check-lean.mjs` の実行には `elan` / `lean` 4.36.0 と事前ビルド済み Mathlib キャッシュ（`lake exe cache get`）が必須であり、軽量な検証環境での再現ハードルが高い。
- **再現・破綻シナリオ**:
  コントリビュータやフォーク保守者がスクリプト修正時に一部のテストしか実行せず、シェルスクリプト側と `.mjs` 側の仕様同期（例: `pnp.sh` の `format_py` と `outside-guard.mjs`）が崩れるリスクがある。
- **修正案**:
  ルートに軽量なテスト実行エントリポイント（例: `tools/run-tests.sh` や GitHub Actions のテスト専用ワークフロー）を追加し、Node テスト・Bash テストを一括実行できるようにする。
