# シャンテン計算のLean4正当化計画

**更新:** 2026-11-25

この文書は現在の作業範囲と完了条件を定める。現在の成果と未解決条件は
[進捗台帳](SHANTEN_LEAN4_PROGRESS.md)、検証履歴は[検証記録](SHANTEN_LEAN4_VERIFICATION.md)、
性能の結果は[性能測定記録](SHANTEN_LEAN4_PERFORMANCE.md)に記録する。
旧実装順序、完了済みの導入手順、撤回した探索方針は
[アーカイブ](archive/README.md) に保存した。現在のTODOとして使わない。

## 目的と維持する契約

Leanで数学的仕様と計算可能な探索の一致を証明し、その仕様と証明を人間が納得できる
形で説明するとともに、計算を効率化する。Go計算器の実装・検証は現在の対象外とする。
既存の入力・結果・エラー契約は
[リポジトリのREADME](../../README.md) を参照する。

- 37種入力の赤5を計算時に通常5へ統合する。固定面子は暗槓も含む。
- 面子手は常に適用可能。七対子・国士無双は固定面子がない場合だけ適用する。
- 和了は `-1`、テンパイは `0`。総合値は適用可能な形の最小値。
- 不正入力はエラーとし、対象外の形や失敗を成功値へ変換しない。
- 結果は決定的で、入力を変更しない。

抽象版の一般探索は34牌種に正規化済みで、固定面子は個数だけを持つ。
R2への段階導入として、固定面子の実牌内容と合算容量を保持する
[容量付きモデル](../../Shanten/Capacity.lean) を別層に追加した。
このモデル上の `Capacity.generalMentsuHandMinimumSearch fixed hand` は、
有効13枚相当・14枚相当手牌すべてで面子手の容量付き仕様との一致・全域性まで証明済み。
14枚相当では未完成手の最適打牌との一致も証明した。
七対子・国士無双も有効13・14枚手の閉形式と容量付き仕様の一致を証明した。
適用可能な3形の最小値を返す総合計算も仕様一致・存在一意性まで証明した。
Lean側の37種入力の検証・正規化と容量付きモデルへの接続も証明した。
Go実装は保留し、Goの契約全体を証明済みとは扱わない。

## 現行目標：理解可能な証明と効率的なLean計算

対象は容量付きモデルの有効な13・14枚相当入力、面子手・七対子・国士無双、
適用可能な形の総合値と、それらに接続するLean側の入力検証・正規化とする。
仕様の意味や対象入力を性能のために変更しない。完成値 `-1`、固定面子がある場合の
特殊形の適用除外、槓の4枚消費を維持する。見えている牌、役、振聴は考慮しない。
14枚相当の打牌選択について既にある保証は面子手に限り、総合値にも証明済みとは扱わない。

### 利用想定と性能目標

牌譜解析に合わせて面子手・七対子・国士無双のシャンテン数を計算する。
1半荘あたり約800回（18打 × 4人 × 11局 = 792回）の呼び出しを想定し、
**平均1ms以下**を最低限の性能目標とする。
重要なのは呼び出し回数の厳密な値ではなく、半荘の牌譜解析全体を数秒に抑えるための
オーダーである。例えば1回の呼び出し全体が平均1msなら、約800回で計算に約0.8秒かかる。
牌譜の読み込みなど他の処理もあるため、この目標だけで解析全体の所要時間は保証されない。

目標の判定に先立ち、平均の単位（3形をまとめた計算か各形か）、入力検証などの計測範囲、
牌譜からの入力分布、実行方式・環境、初期化の扱いと時間切れの扱いを定める。
Leanの測定と将来の実利用環境での性能を混同しない。Go実装は引き続き対象外とする。

色ごとの呼び出し間キャッシュを実牌譜3半荘で試験した。
結果は[性能測定記録](SHANTEN_LEAN4_PERFORMANCE.md#実牌譜による色別キャッシュの試験2026-12-07)、
事前注入などの残課題は[高速化方針](SHANTEN_LEAN4_ALGORITHM_DESIGN.md#色別キャッシュの実験と残課題)に記録する。
これは広い分布での性能目標の達成や実験版の一般証明の完了を意味しない。
証明と説明の作業は引き続き現行目標に含む。

### 1. 仕様と証明の道筋を整理する

- 完成形、1手のドロー・交換、最短完成距離とシャンテン数の関係を、前提とともに説明する。
  13枚相当のテンパイ、14枚相当の完成と打牌、特殊形の適用不可を具体例で示す。
- 固定面子と槓を含む4枚制限と、見えている牌の残り枚数を考慮しないことを区別する。
  37種入力の検証・赤5正規化と34種の計算モデルの境界も示す。
- 完成目標の不足枚数が最短距離となる理由、各形の計算から総合値までの主要定理、
  前提・結論・依存関係を図または説明で示す。基準探索、宣言的仕様、具体例を区別する。
- `assert_no_sorry` が対象とする主要出口定理と推移的依存、許容される
  `native_decide` の信頼境界を明記する。Lean内の証明をGo実装の証明と混同しない。

**完了条件:** 麻雀を知る読者が、実装内部の全補題を読まなくても、仕様の意図・対象外と
主要な証明の筋道を具体例から追える。説明と定理の対応をレビューし、未解決点を記録する。

### 2. 性能の基準を測定する

- Leanで実行可能な計算を測り、計算時間と証明・ビルド時間を分けて記録する。
  実行方式、Lean・依存関係の版、環境、入力、反復回数、測定対象を明示する。
  短い計算は同じ入力を基本100回実行した合計時間を回数で割り、1回あたりの時間を求める。
  これは個別入力の反復平均であり、牌譜全体の入力分布による平均とは区別する。
- 13・14枚相当、固定面子0〜4組、槓、完成・テンパイ・未完成の遠い手を含む代表入力を用意する。
  固定面子なしの面子手探索も含め、時間・メモリと可能なら候補数を測る。
- 時間切れ・資源不足も条件とともに結果として記録し、計算できたケースのみで代表させない。
  計算結果の正しさは性能測定とは別に確認する。

**完了条件:** 再現可能なベースラインと主なボトルネックを記録する。
利用想定の平均1ms以下を判定できるよう、対象ワークロードと測定・集計条件を定める。
メモリ目標や制限時間も別途定める。測定前に性能達成を主張しない。

### 3. 効率的な面子手計算を設計・証明する

既存の容量付き一般探索は完成候補を列挙して固定牌込み容量で絞る。
これを証明済みの基準として当面維持する。高速版は、色別DPを基本とし、
数牌の色内計算に牌種順DPを使う[高速化方針](SHANTEN_LEAN4_ALGORITHM_DESIGN.md)に沿って
設計・証明する。実装と性能目標の達成は未確認。

- 固定牌の占有と槓の残余容量を反映し、局所状態の意味と組み合わせ条件を明示する。
- 遷移の健全性・網羅性と最小値の保存を証明する。面子数・搭子数だけの評価式を
  証明なしに正しいと仮定しない。
- 有効な13・14枚相当入力すべてで、高速版の結果が容量付き面子手仕様と同値であり、
  結果が存在することを証明する。既存の基準探索との値一致も導く。
- 七対子・国士無双の既存の閉形式を再利用し、適用不可の扱いと総合値の仕様一致・
  全域性を高速版に接続する。既存の公開API・保証を変更する場合は影響と移行方針を明示する。

**完了条件:** 最適化に固有の状態・遷移から仕様までの一般証明が揃い、
既存の対象入力と結果の意味を維持する。試験例の一致だけを一般証明とは扱わない。

### 4. 境界例と性能を検証する

- 四枚使い、固定牌との容量競合、槓、複数の分解、雀頭候補の競合、
  特殊形の適用除外を含む回帰例を確認する。
- 基準探索が実行可能な入力では高速版と比較する。重い入力では独立に確認可能な
  期待値も用意する。比較試験は一般証明の代わりではなく、取り違えを検出する補助とする。
- 同一条件で最適化前後の時間・メモリを比較し、段階2で定めた数値目標を判定する。
  未達ならボトルネックを再調査し、手法の見直しと証明・測定を繰り返す。

**完了条件:** 回帰例と一般証明が通り、定めた性能目標を再現可能な測定で満たす。

### 5. 公開入口と説明を整える

高速版を標準の計算入口に採用する場合は、入力検証から形別・総合値までの保証を引き継ぎ、
主要出口定理を `assert_no_sorry` の検査対象に加える。基準探索や既存APIの扱いを明示し、
仕様・証明の説明、ソース構成、性能測定手順を更新する。

**全体の完了条件:** 人間による仕様・証明の説明のレビュー、全対象入力での高速版の
仕様一致の一般証明、合意した性能目標の再現可能な達成が揃うこと。
各段階の成果・未解決点は進捗台帳、検証コマンドと結果は検証記録、
性能測定の結果は性能測定記録に記載する。

## ファイル構成と読む順序

[MentsuHand.lean](../../Shanten/MentsuHand.lean) は公開import用の入口に限定する。
実装は [MentsuHand/](../../Shanten/MentsuHand) 以下の共通基盤・`Scan`・`Search` に分割した。
面子手の名前空間 `Shanten` と公開定義・定理名は維持し、証明内容は変更していない。

[SevenPairs.lean](../../Shanten/SevenPairs.lean) も公開import入口とし、
[SevenPairs/](../../Shanten/SevenPairs) 以下を基本定義・カウント補題・完成形への接続・
交換戦略・到達性に分割した。汎用の不足枚数と交換操作は
[Exchange.lean](../../Shanten/Exchange.lean) で面子手と共有する。
七対子の読む順序と改名対応は [構造文書](../SHANTEN_LEAN_STRUCTURE.md#七対子の構成と読む順序)
を参照する。以下は面子手の構成表である。

容量付きモデルは [Capacity.lean](../../Shanten/Capacity.lean) を入口とし、
[Basic](../../Shanten/Capacity/Basic.lean)（固定面子・残余容量）、
[Specification](../../Shanten/Capacity/Specification.lean)（容量付き仕様・旧仕様との対応）、
[Reachability](../../Shanten/Capacity/Reachability.lean)（容量を守る目標到達）、
[Search](../../Shanten/Capacity/Search.lean)（容量付き候補と最小値）、
[Totality](../../Shanten/Capacity/Totality.lean)（一般入力の全域性・仕様一致）、
[Fourteen](../../Shanten/Capacity/Fourteen.lean)（14枚相当の仕様一致・完成値）、
[Discard](../../Shanten/Capacity/Discard.lean)（最適打牌・打牌後最小値との対応）、
[SevenPairsAndThirteenOrphans](../../Shanten/Capacity/SevenPairsAndThirteenOrphans.lean)（特殊形の計算と容量付き仕様一致）、
[Overall](../../Shanten/Capacity/Overall.lean)（3形の総合計算と仕様一致）、
[Examples](../../Shanten/Capacity/Examples.lean)（R2のA/B受入例・計算結果）の順に読む。
既存の抽象仕様を置き換えるものではなく、名前空間 `Shanten.Capacity` で区別する。
特殊形の閉形式そのものの証明は
[SevenPairsAndThirteenOrphans.lean](../../Shanten/SevenPairsAndThirteenOrphans.lean) に置き、
七対子の完成カウント・国士の完成目標・共有の不足数と到達補題を再利用する。
37種の入力境界は [Input37.lean](../../Shanten/Input37.lean) を入口とし、
[Basic](../../Shanten/Input37/Basic.lean)（添字・物理容量・整数正規化）、
[Validation](../../Shanten/Input37/Validation.lean)（検証・面子認識・エラー）、
[Correctness](../../Shanten/Input37/Correctness.lean)（保存・容量付きモデルへの接続）、
[Examples](../../Shanten/Input37/Examples.lean)（受理・拒否の回帰検査）の順に読む。

| 層 | モジュール | 責務 |
|---|---|---|
| 共通 | [Basic](../../Shanten/MentsuHand/Basic.lean) | ターツ、状態・選択の型、選択が使う牌。 |
| 共通 | [ChoiceGrouping](../../Shanten/MentsuHand/ChoiceGrouping.lean) | 代表牌による選択列の分類と重複度を保つ順列性。 |
| 共通 | [State](../../Shanten/MentsuHand/State.lean) | 遷移、履歴不変条件、到達関係、34牌種順。 |
| 共通 | [Targets](../../Shanten/MentsuHand/Targets.lean) | 完成目標と探索状態の対応。 |
| 共通 | [Exchange](../../Shanten/MentsuHand/Exchange.lean) | 共有の交換・到達補題の面子手完成形への特殊化。 |
| 共通 | [Decomposition](../../Shanten/MentsuHand/Decomposition.lean) | 雀頭＋4ブロック分解、選択列、完成後4枚制限。 |
| 牌種順走査 | [Scan/Basic](../../Shanten/MentsuHand/Scan/Basic.lean) | 枚数制限付き遷移とバッチ走査の関係。 |
| 牌種順走査 | [Scan/Paths](../../Shanten/MentsuHand/Scan/Paths.lean) | 前向き経路、不変条件、バッチとの接続。 |
| 牌種順走査 | [Scan/DecompositionPaths](../../Shanten/MentsuHand/Scan/DecompositionPaths.lean) | 分解の任意の順列から合法な経路を構成。 |
| 牌種順走査 | [Scan/Grouping](../../Shanten/MentsuHand/Scan/Grouping.lean) | 分解から34牌種順バッチ走査と完了状態を構成。 |
| 牌種順走査 | [Scan/Completion](../../Shanten/MentsuHand/Scan/Completion.lean) | 走査状態から完成目標・シャンテン仕様への条件付き接続。 |
| 完成形探索 | [Search/Enumeration](../../Shanten/MentsuHand/Search/Enumeration.lean) | 完成形候補の列挙、牌集合DP、妥当性判定。 |
| 完成形探索 | [Search/TargetDP](../../Shanten/MentsuHand/Search/TargetDP.lean) | 不足数を累積する完成形DPと所属の特徴付け。 |
| 完成形探索 | [Search/Minimum](../../Shanten/MentsuHand/Search/Minimum.lean) | 最小目標距離と到達距離の下界。 |
| 完成形探索 | [Search/Reachability](../../Shanten/MentsuHand/Search/Reachability.lean) | 目標距離を実現する引牌・交換列の構成。 |
| 完成形探索 | [Search/Correctness](../../Shanten/MentsuHand/Search/Correctness.lean) | 最小目標距離と数学的シャンテン仕様の対応。 |
| 完成形探索 | [Search/Totality](../../Shanten/MentsuHand/Search/Totality.lean) | 一般13枚相当手牌の全域性とターゲットDPの仕様一致。 |
| 完成形探索 | [Search/BlockSearch](../../Shanten/MentsuHand/Search/BlockSearch.lean) | 手牌消費・不足数を持つブロック探索と仕様一致。 |
| 検証例 | [Examples](../../Shanten/MentsuHand/Examples.lean) | 重複ターツ、雀頭なし、孤立牌、嵌張、4枚制限の回帰証明。 |

一般手牌の計算を読む場合は共通基盤から `Search` を表の順に読む。
与えられた分解の牌種順走査を読む場合は、共通基盤から `Scan` を表の順に読む。
`Scan/Completion` は仕様への接続に `Search/Totality` も利用するが、`Search` は
`Scan` に依存しない。`Examples` は両方をimportし、公開入口のビルドで検証する。

旧 `GeneralMentsuHand.lean` は探索方式に合わせて `Search/BlockSearch.lean` へ移動した。
直接importしていた場合は `Shanten.MentsuHand.Search.BlockSearch` または公開入口
`Shanten.MentsuHand` に置き換える。`generalMentsuHand...` 等の公開名は互換性のため維持する。

## 完了した目標：国士無双の最大シャンテン数13

[ThirteenOrphans.lean](../../Shanten/ThirteenOrphans.lean) で、固定面子なしの有効な13枚手
すべてに国士無双の仕様値が存在して13以下となることと、その上界を達成する手牌の
存在を証明した。出口定理は `thirteenOrphansShanten_maximum`、
値の存在は `thirteenOrphansShanten_exists`。

既存の閉形式 `kokushiShanten` の算術的上界だけではなく、
`IsShapeShanten` の最短到達距離を使う。任意の完成目標まで不足牌数だけの手順で到達し、
中張牌だけの具体例では完成に必要な14枚すべてが不足することから最短距離14を示す。
閉形式と仕様値の一般的な一致や14枚手への拡張は、この成果には含めない。

## 完了した中間目標：与えられた分解のバッチ走査

`MentsuHandBlockDecomposition hand` が与えられた場合に、その全選択を
固定34牌種順の `AppliesMentsuHandTileBatchScan` で実行できることを示した。
出口定理は `MentsuHandBlockDecomposition.exists_tileBatchScan_complete`。
重複度を保つ順列からコピー制限付き経路を構成し、既存の
`AppliesMentsuHandGroupedTileBatches` を経て牌種順のバッチ走査へ接続する。

### 出口の命題

任意の手牌 `hand` とその分解 `d` から、次を満たす `final` を構成する。

1. `initialMentsuHandState` から `mentsuHandTileOrder` を走査する。
2. 選択列は `d.blockChoices` を牌種順にグループ化した全選択である。
3. `final.pair = some d.pair` が成立する。
4. `IsMentsuHandBlockSearchComplete hand final` が成立する。

経路・バッチ・探索成功・個々の遷移の妥当性を入力前提として残さない条件を満たした。
レビューの「東の雀頭と12萬ターツ4組」の13枚手も具体例として最終状態まで検査した。
これは**与えられた分解の列挙**であり、一般手牌の最小値一致とは別の命題である。

### 完了した実装順序

1. 重複度付き包含から、走査途中の使用牌・ブロック数・補完牌の上限を導いた。
2. 処理済みの雀頭選択と `state.pair` を対応付け、雀頭を含む経路を構成した。
3. 各グループの経路を分解から生成し、34牌種順の全走査と完了状態へ接続した。

一般手牌に対する探索の被覆性・最小値一致は、この分解定理だけからは導かれない。
以下の別の一般ブロック探索で証明した。

## 完了した主目標：一般手牌の面子手シャンテン数

入力は `ValidCounts hand` と `tileCount hand + 3 * hand.fixedMelds = 13` を満たす
任意の手牌。雀頭なし・孤立牌・ブロック不足も含め、分解の存在を要求しない。

[Search/BlockSearch.lean](../../Shanten/MentsuHand/Search/BlockSearch.lean) に、
次の有限探索を実装した。

1. 完成後の雀頭候補と `4 - hand.fixedMelds` 個の面子候補を順に選ぶ。
2. ブロックごとに、まだ使っていない手牌から一致する牌を消費し、不足牌数を加算する。
   手牌から割り当てる部分は空・1枚・嵌張でもよく、雀頭がなくても探索できる。
3. 完成後4枚制限を越える候補を各段階で排除し、最小不足牌数から1を引く。

これは既存のターゲットDPの名前を変えた入口ではなく、使用牌と不足数を保持する
別の状態・遷移による探索である。ただし全完成ブロック候補を列挙するため、
高速な通常の面子・ターツ数DPや枝刈りまで完成したという意味ではない。
旧牌種順バッチ走査を変更せず、新探索は雀頭・面子ブロックの順に処理する。

### 満たした完了条件

- 各ブロック追加後も牌を二重使用せず、不足数が完成候補までの不足距離に一致する。
- 妥当な全完成形候補を探索が被覆し、探索中の完成候補は必要面子数と4枚制限を満たす。
- 新しい探索の候補距離集合が既存の全ターゲットDPと一致する。
- `generalMentsuHandMinimumSearch_eq_some_iff` が `IsShapeShanten` との双方向の一致を与える。
- `generalMentsuHandMinimumSearch_exists_unique` が全対象手牌の結果の存在と一意性を与える。
- `generalMentsuHandMinimumSearch_optimal` が最小値を実現する探索状態の存在を与える。

数学的仕様との接続には既存のターゲットDPの証明を再利用するが、
新探索の遷移の不変条件・被覆性・距離集合の一致は別途証明した。
証明した対象は13枚相当・正規化34牌種・固定面子数だけの現行モデルに限る。
14枚手や固定面子の実牌内容の検証まで完成したとは扱わない。

## 完了した段階導入：容量付きモデル（R2）

### モデルと受入条件

- 固定面子は `List Capacity.FixedMeld` として経路全体で不変にする。
  通常の面子は既存 `Meld` を再利用し、槓は別の構成子で4枚を消費する。
  リスト長ではどちらも1面子であり、暗槓も特殊形を適用不可にする。
- `remainingCapacity fixed tile` は `4 - (fixedTiles fixed).count tile`。
  `ValidHand` は残余容量だけでなく手元牌と固定牌の**和が4以下**であることを要求する。
  そのため、自然数の減算が0に切り詰められても、固定牌だけで5枚以上ある入力を許さない。
  `hand.fixedMelds = fixed.length` と `fixed.length ≤ 4` も要求する。
- `IsThirteenTileEquivalentHand` は上記の有効性と
  `tileCount hand + 3 * fixed.length = 13`。槓の4枚消費は容量に反映しつつ、
  手牌枚数の換算では1面子として扱う。
- 容量付き `Complete` は容量の有効性と既存の構造的完成条件の積。
  容量付き `HandStep` は既存遷移に加えて開始手・終了手の容量有効性を要求する。
  ドロー・交換の構成補題は引く牌の残余枠を検査し、完成目標も同じ容量に従う。
- `ReachesHand` は0手の場合も有効性を要求する。
  `ReachesCompletion` は容量付きの経路と完成先、
  `IsShapeShanten` はその最短距離から1を引いた値を表す。
  値の一意性に加え、以下の13枚相当の容量付き一般探索との一致も証明済み。

[受入例](../../Shanten/Capacity/Examples.lean) はレビューのA/Bについて、
入力の有効性だけでなく最短距離を検査する。
`inputA_shanten` は最短2手・値1、`inputB_shanten` は最短1手・値0。
Aの0手・1手の完成を否定し、東から白への交換と白のドローで2手を構成する。
Bは東を1枚引いて完成する。容量超過のドロー・交換、槓の残余容量0、
固定牌だけで容量を超える文脈の拒否も検査する。

### 旧モデルとの対応と再利用範囲

固定文脈を忘れる射影では、手元牌を既存の `Hand` のまま再利用する。

| 範囲 | 対応・再利用条件 |
|---|---|
| 有効性・完成形 | `ValidHand.validCounts` と完成条件の第2成分で旧モデルへ射影できる。逆方向には固定牌込みの容量検証が必要。 |
| 遷移・経路 | `HandStep.toAbstract`・`ReachesHand.toAbstract`・`ReachesCompletion.toAbstract` で距離を保って射影できる。旧経路を容量確認なしで持ち上げることはできない。 |
| 最小値 | `IsShapeShanten.abstract_le` により、両モデルで値が存在すれば旧値は容量付き値の下界。固定面子があれば一般に等しくない。 |
| 固定面子なし | `ValidHand [] hand` の下で `isShapeShanten_nil_iff` が3形すべての仕様一致を与える。既存の七対子・国士・面子手の値定理はこの条件で再利用できる。 |
| 牌の算術 | `exchangeCounts_*` や不足枚数の下界は既存の演算・射影を通して再利用できる。 |
| 一般探索 | 候補列挙・手牌消費を再利用し、完成後の手元牌と固定牌の合算容量で候補をフィルタする。13枚相当の被覆性・経路構成・最小値一致・全域性は接続済み。旧探索の最小値をそのまま返すのではない。 |

### 一般探索への接続（推奨順序4の冒頭・完了）

`Capacity.generalMentsuHandMinimumSearch fixed hand` は、
既存の `GeneralMentsuHandState` とブロック消費・不足枚数の計算を再利用する。
全完成候補のうち `state.completed + fixedTiles fixed` が4枚制限を守るものだけを残し、
残った候補の不足枚数の最小値から1を引く。
容量判定は完成候補の段階で行う。この接続時には枝刈り・性能最適化を対象としなかった。

- `mem_generalMentsuHandStates_iff`：容量を守る全完成形と探索状態の対応を証明する。
- `generalMentsuHandState_reaches`：各候補の不足枚数で容量を守る完成経路を構成する。
  共有の `ReachesTargetExchange` に目標方向の交換列の構成を抽出し、
  既存の抽象経路・新しい容量付き経路の双方へ、それぞれの有効性条件付きで変換する。
- `exists_state_of_reachesCompletion`：任意の容量付き完成経路から、
  その経路長以下の不足枚数を持つ探索状態を得る。
- `exists_complete_target`：固定面子1組が占有する字牌は高々1種であることを使い、
  未占有の字牌から必要な刻子と雀頭を構成する。入力に完成目標の存在を仮定しない。
- `generalMentsuHandMinimumSearch_eq_some_iff` /
  `generalMentsuHandMinimumSearch_exists_unique` /
  `generalMentsuHandMinimumSearch_optimal`：
  `IsThirteenTileEquivalentHand fixed hand` だけを条件に仕様一致・存在一意性・最適状態を証明する。
- `generalMentsuHandMinimumSearch_nil`：固定面子なしの対象入力では抽象版の計算結果と一致する。

R2の `inputA_search` / `inputB_search` は実際の探索を `decide` で計算し、
結果がそれぞれ `some 1` / `some 0` であることを検査する。槓を含む計算例も検査済み。
従来の `Shanten.generalMentsuHandMinimumSearch` は抽象版として維持し、
固定面子の実牌容量を考慮する呼出側は `Shanten.Capacity` の関数へ固定文脈を渡す。

37種の統合前容量検証と正規化後の値不変性は以下の入力層で証明した。
Go言語上のデータ・整数演算・エラーへの対応は保留する。
13枚相当の接続に続き、以下の14枚相当への拡張も完了した。

### 14枚相当の打牌選択と仕様一致（完了）

`IsFourteenTileEquivalentHand fixed hand` は `ValidHand fixed hand` と
`tileCount hand + 3 * fixed.length = 14` を要求する。
同じ `generalMentsuHandMinimumSearch` を使い、完成目標と手牌の枚数が等しい場合の
共有交換列を再利用して、不足枚数ちょうどの容量付き経路を構成する。
13枚相当向けの既存定理の型・保証は維持した。

- `generalMentsuHandMinimumSearch_eq_some_iff_of_fourteen` /
  `generalMentsuHandMinimumSearch_exists_unique_of_fourteen` /
  `generalMentsuHandMinimumSearch_optimal_of_fourteen`：
  有効14枚相当入力すべてで仕様一致・結果の存在一意性・最適状態を保証する。
- `generalMentsuHandMinimumSearch_eq_neg_one_iff`：
  完成形であることと、探索結果が `some (-1)` であることが同値。
- `discardHand` は手元牌だけを1枚減らす。実際に持つ牌を捨てると有効性を保ち、
  `IsFourteenTileEquivalentHand.discard` が有効な13枚相当入力を与える。
  固定面子から牌を捨てたり、固定面子数を減らしたりしない。
- `discardSearchResults` は持っている牌種だけを列挙し、
  各打牌と13枚相当探索の結果の組を返す。`minimumDiscardSearch` はその最小値。
- 未完成手では `generalMentsuHandMinimumSearch_eq_minimumDiscardSearch` が
  14枚相当の値と打牌後最小値の一致を保証する。
  各打牌で不足枚数は減らず、最適完成目標に対して余剰の牌を捨てれば不足枚数を保てることを使う。
- `optimalDiscards` はその最小値を達成する全打牌種を返す。
  `mem_optimalDiscards_iff` と `optimalDiscards_nonempty` で、
  未完成の有効14枚相当入力では全候補が合法で最適、かつ少なくとも1候補あることを保証する。

完成済みの手牌は打牌すると値が変わるため、打牌後最小値との一致の対象から除外する。
計算側は先に一般探索で完成値 `-1` を確認し、未完成の場合に打牌候補を使う。
回帰例は容量により最適打牌が1種／複数種となる場合、値1の未完成手、
完成値 `-1` と打牌後値0の違い、持っていない牌の除外、槓を含む14枚相当完成形を実計算で検査する。
この打牌選択の保証は面子手に限る。特殊形の一般計算は以下で別途接続した。

### 七対子・国士無双の一般計算と仕様一致（完了）

固定面子なし・4枚制限を満たす13枚手または14枚手を対象とする。
[SevenPairsAndThirteenOrphans.lean](../../Shanten/SevenPairsAndThirteenOrphans.lean)
で次の閉形式を最短完成距離から証明した。

- `sevenPairsShanten hand = 6 - pairCount hand + (7 - distinctTileCount hand)`。
  最後の減算は自然数の切り詰め減算。四枚使いも1対種として数える。
  既存の対種をすべて含み、登場牌種を可能な限り含む7種の完成目標を構成する。
  目標の不足枚数と保持できる対種・登場種の総和から、全完成形に対する下界を証明する。
- `kokushiShanten hand = 13 - kokushiDistinctCount hand - 対の有無`。
  対は么九牌に限って数える。既に対があればその牌を雀頭に選び、
  なければ任意の么九牌を選ぶことで全目標の中の最小不足枚数を達成する。
- 出口定理は `sevenPairsShanten_isShapeShanten` /
  `kokushiShanten_isShapeShanten`。いずれも完成距離の上界だけでなく最小性を含む。
  13枚手はドローと交換、14枚手は同枚数交換の共有証明を再利用する。

[Capacity/SevenPairsAndThirteenOrphans.lean](../../Shanten/Capacity/SevenPairsAndThirteenOrphans.lean) は
`sevenPairsSearch hand` / `thirteenOrphansSearch hand` を公開する。
固定面子がなければ閉形式の `some value`、あれば `none` を返す。
有効13・14枚相当入力では `sevenPairsSearch_eq_some_iff` /
`thirteenOrphansSearch_eq_some_iff` が容量付き `IsShapeShanten` と同値になる。
`*_eq_none_iff` は `none` が適用不可と同値であることを保証し、
暗槓も例外にしない。固定文脈との整合・容量・枚数の入力検証は別の前提であり、
これらの関数は不正入力の検証器ではない。

回帰例は13枚テンパイ・14枚完成、四枚使いと牌種不足、中張牌の対の除外、
么九牌の刻子、国士の最大値13、暗槓を含む適用除外を検査する。
3形の最小値を返す計算APIと、その総合仕様への接続は以下で完了した。

### 適用可能な3形の総合値（完了）

対象は `ValidHand fixed hand` を満たし、
`tileCount hand + 3 * fixed.length` が13または14となる入力。
[Specification.lean](../../Shanten/Capacity/Specification.lean) の
`Capacity.IsOverallShanten fixed hand value` は、
いずれかの形でその仕様値を達成し、全形の仕様値以下となることを要求する。
計算関数の結果を定義に使わず、一意性と、値−1がいずれかの完成形と同値になることを証明した。

[Overall.lean](../../Shanten/Capacity/Overall.lean) の
`shapeSearch fixed hand shape` は既存3形の計算への共通窓口、
`overallMinimumSearch fixed hand` は既存の `minOption` による最小値。
特殊形が適用不可なら `none` として除外し、0などへ置き換えない。

- `shapeSearch_eq_some_iff` / `shapeSearch_eq_none_iff`：
  有効13・14枚相当入力で、形の仕様値・適用不可とそれぞれ同値。
- `overallMinimumSearch_eq_some_iff` / `overallMinimumSearch_exists_unique`：
  同じ対象入力すべてで、総合仕様との双方向の一致と結果の存在一意性を保証する。
  面子手の全域性により、適用可能な候補がなくなることはない。
- `overallMinimumSearch_of_fixed`：固定面子があれば面子手の計算結果そのものとなる。
- `overallMinimumSearch_neg_one_le` / `overallMinimumSearch_eq_neg_one_iff`：
  結果は−1以上で、値−1といずれかの形の完成が同値。
- `overallMinimumSearch_nil`：固定面子がない対象入力では、
  既存の抽象仕様 `Shanten.OverallShanten` と一致する。

回帰例はR2のA/Bと14枚相当未完成手の値1、および3形それぞれの完成による総合値−1を検査する。
固定面子なしの完成例では、構造的完成・特殊形の閉形式と一般定理を使い、
巨大な面子手候補集合の全評価は行っていない。基準探索の性能最適化は現行目標で扱う。
37種入力の検証器・赤5正規化は以下で別途接続した。
Go実装と容量付きモデル全域での追加の数値上限は対象外。

### 37種入力の容量検証・正規化（Lean側・完了）

`Input37.Counts37 := Fin 37 → Int` で負数も表現する。
添字は契約どおり赤5が0・10・20、通常数牌が1..9・11..19・21..29、字牌が30..36。
`MeldInput` は種類文字列と全実牌カウントを保持し、`Input` は手元牌と固定面子リストを持つ。
`Valid` は次を計算器から独立した条件として要求する。

1. 手元牌・各固定面子の各欄が非負。
2. 手元牌と全固定面子の合計が、赤5は1、通常5は3、その他は4以下。
3. 固定面子が4組以下で、手元牌数と面子数から13枚相当または14枚相当になる。
4. 種類と正規化後の牌が、順子・刻子・4枚の槓のいずれかに一致する。
   暗槓・大明槓・加槓はいずれも1組であり、加槓は元のポンを別に追加しない。

`validateAndNormalize` は非負性、物理容量、面子数、手元枚数、面子の構造の順に検査し、
失敗時は牌添字・面子添字などを持つ `ValidationError` を返す。
成功時だけ `NormalizedInput`（固定面子と34種手牌）を返す。
面子の構造認識には正規化した整数カウントを使うが、負数を丸めたり、
物理容量違反を統合後の4枚制限だけで受理したりしない。
自然数カウントへの変換にも非負性の証明を要求する。

- `normalizeCounts_sum` / `capacity_fiber`：
  整数上の赤5統合は総枚数を保存し、各34種に対応する物理容量の合計は4。
- `validateAndNormalize_accepts_iff`：
  成功結果の存在と `Valid input` が同値。検証の健全性と完全性を保証する。
- `parsedMelds_counts` / `validateAndNormalize_valid`：
  槓の4枚を含む固定牌と枚数を保存し、成功結果が容量付き13・14枚相当入力となる。
- `validated_overall_eq_some_iff` / `validated_overall_exists_unique`：
  成功結果には既存の総合計算の仕様一致・存在一意性を追加仮定なしで適用できる。
- `normalized_equivalent` / `overall_normalization_invariant`：
  両入力が受理され、正規化後の手元牌・各面子の種類と牌内容が同じなら、
  赤の物理的割当てが異なっても、正規化された固定文脈・手牌と総合値は同じになる。

回帰例は3色の赤混在13・14枚手、赤を含むチー・ポン・3種の槓の受理、
赤2枚・通常5の4枚・固定面子との合算超過、負数の相殺、不正面子・不明な種類、
枚数不整合と5組の固定面子の拒否を検査する。
この層はLeanの数学的整数と既存34種仕様への接続であり、
Goの機械整数・データ変換・エラーラップの実装や検証は含まない。

## 現在の作業で維持する境界

- `mentsuHandTargetMinimumSearch` と `IsShapeShanten` の条件付き同値は既に証明済み。
  バッチ走査の新規成果と混同しない。
- 旧一選択走査は同一牌種で複数ブロックを選べないため、
  バッチ走査との単純な同値を目標にしない。
- 牌種順への再配置に `List.Sublist` を要求しない。重複度を保持すること。
- 現在の分解構造は、雀頭と合計4ブロック、完成後の4枚制限を前提とする。
  一般手牌の被覆性は、この構造ではなく新しい一般ブロック探索で保証する。
- 存在する経路を別の関係へ変換するだけの補題を、経路生成の完了として数えない。

旧一選択走査とその挿入・skip専用証明、元の分解順序に固定した経路構成は
2026-11-16に実装から削除した。履歴資料の同名宣言を現在のAPIとして使わない。
共有の部分列単調性や順列不変性は、重複度付き包含の証明でも使えるため維持する。

## 後続課題（現在の完了条件には含めない）

| 範囲 | 必要な成果 |
|---|---|
| 追加の上限 | 容量付きモデル全域での一般到達上限。数値目標と前提を別途確定する。3形の最小値との仕様一致・全域性・下界−1は証明済み。 |
| Go実装・適合性（保留） | 現段階では実装しない。再開時にLeanとの状態・遷移・評価の対応表、共有fixture、入力・エラー境界を扱う。 |

これらの成果物を廃止したのではなく、現行のLean目標と分離している。
後続課題を開始するときは、その対象・入力条件・完了定理をこの文書と台帳に明示する。

## 検証方針

関連する最小のLean検査を実施し、実行したコマンドと対象コミットを検証記録に残す。
証明変更では、一般定理に加え、雀頭の代表牌が後になる例、同一牌種の複数ブロック、
重複度・4枚制限の境界を確認する。文書のみの整理で証明完成やビルド成功を追加報告しない。

最適化の正当性は一般定理で証明し、基準探索との比較や独立した期待値による回帰検査を
別途行う。将来のGo実装の適合性はLean検査とは別に確認する。
