# Mahjong Shanten Calculation

Capacity-aware shanten calculation in Lean 4 for mentsu hands, seven pairs,
and thirteen orphans. The former Go package and executable are retired. Use
the Lean library or the `hand-snapshot-shanten` JSON executable instead.

The mentsu-hand implementation minimizes missing tiles over valid pair-and-set
targets, partitioned by suit and honors. Fixed meld occupancy constrains each
target tile kind to the four-copy physical limit; kans count as one set while
occupying all four tiles. The JSON executable retains the `aka37-shanten/v2`
batch contract. Its [cached suit DP](Shanten/Experimental/SuitDP/Global.lean)
is proved equivalent to the capacity-aware search for valid inputs with a
sound cache.
Build it with `lake build hand-snapshot-shanten`. With no arguments it accepts
one batch JSON document. With `--jsonl` it accepts and returns one batch per line;
each batch starts with an empty suit cache, and invalid input terminates the
process with an error.

User-facing documentation for the contract, domain terminology, and Lean model
is indexed in [docs/](docs/README.md).
The current Lean source layout is documented in
[docs/SHANTEN_LEAN_STRUCTURE.md](docs/SHANTEN_LEAN_STRUCTURE.md).
Terminology shared by the JSON contract, Mahjong model, and Lean proofs is documented
in [docs/GLOSSARY.md](docs/GLOSSARY.md).
Project plans, progress records, and reviews are grouped separately in
[docs/project/](docs/project/README.md).

## Input

The CLI accepts a JSON object with a `snapshots` array. Each entry contains
`standing_tile37_codes` and `fixed_melds`; each meld supplies `call_kind` and
`tile37_codes`, including all four tiles
of a kan. An ankan is a fixed meld even though it preserves menzen status.
Call source, called-tile position, discards, and visible tiles are not inputs.

Lean's `Shanten.Capacity.ofHandSnapshot` projects the shared normalized
`MahjongDomain.HandSnapshot` into the capacity-aware model, retaining standing
counts and fixed-meld occupancy while forgetting call details. This projection
does not validate the input; callers must check the capacity and size
conditions. Use `Shanten.Input37.validateAndNormalize` for signed input that
retains red-five identity.

The tile codes and their physical capacities are:

| Indices | Tiles | Capacity per kind |
| --- | --- | --- |
| 0, 10, 20 | Red 5m, 5p, 5s | 1 |
| 1..9 | Normal 1m..9m | 3 for 5m, otherwise 4 |
| 11..19 | Normal 1p..9p | 3 for 5p, otherwise 4 |
| 21..29 | Normal 1s..9s | 3 for 5s, otherwise 4 |
| 30..36 | East, South, West, North, White, Green, Red | 4 |

Counts must be nonnegative and respect these capacities across standing tiles
and all melds combined. The adapter merges red fives into ordinary fives for
calculation; it must not change the source input or shanten meaning.

With `m` fixed melds, `0 <= m <= 4`, the standing tile count must be either
`13 - 3*m` or `14 - 3*m`. Each chi is three consecutive ranks in one numbered
suit; each pon is three identical kinds; each kan is four identical kinds,
after merging red fives. Each kan counts as one fixed set. Added kans replace
their original pon, rather than adding another meld. Pre-rinshan transient states
are not separately distinguished; only the supplied tile composition is evaluated.

## Result

Tenpai is `0`, completion is `-1`, and all applicable shanten values are at least
`-1`. `MentsuHand` is always applicable.

The CLI returns `contract_version` and a `snapshots` array in input order.
The `seven_pairs_applicable` and `thirteen_orphans_applicable` flags are true
exactly when there are no fixed melds. If false, the corresponding value is
`null` and does not participate in the overall minimum. Thus ankan also
disables both special shapes. The CLI reports per-shape results; Lean callers
can also use `Shanten.Capacity.overallMinimumSearch` for their minimum.

Shanten is structural: do not impose yaku, furiten, visible-tile availability,
or nagashi-mangan conditions.

The CLI rejects invalid input with a diagnostic and nonzero exit status.
Lean callers can validate first and use `Shanten.SnapshotSearch.evaluate`
for the cached three-shape calculation.

For a valid 13- or 14-tile-equivalent snapshot, the
[snapshot correctness theorem](Shanten/Experimental/SuitDP/Global.lean) connects
that entry point to `Capacity.IsShapeShanten`, including `none` for inapplicable
shapes. Any two implementations proved to satisfy this same specification on
the same input must return identical three-shape results. This does not by itself
certify a different revision or establish compatibility of persisted hand keys.

## Checks

For local development with the shared domain, wait-classification, and
shanten-calculation repositories,
keep all three repositories as siblings and open `mahjong.code-workspace` from
their parent directory. This package's Lake configuration uses the sibling
`../mahjong-domain-core` checkout directly.

```sh
lake build Shanten hand-snapshot-shanten
```

[GitHub Actions](.github/workflows/checks.yml) runs `lake build`
on every push and pull request, and supports manual runs. The Lean job uses
`lean-toolchain` and the committed
`lake-manifest.json`, without running `lake update`. A shared-domain regression job
also builds Core and the classification consumer from `main`, exercises their
existing public Lean entrypoints, checks both consumer links to the shared
glossary, and builds the fixed-context
connection package with transitive `sorryAx` checks. Lean jobs record the tested
commit SHAs in the run summary. Core's own CI also builds both consumers from
`main` against each Core push or pull request, so Core changes are checked without
waiting for a consumer commit. This rolling policy is intentional while Core is
evolving; it can later move to pinned revisions plus forward-compatibility CI.

The default Lean build imports [Shanten/ProofChecks.lean](Shanten/ProofChecks.lean).
Its `assert_no_sorry` checks reject transitive `sorryAx` dependencies in the main
exit theorems, including the shared validity proofs, general search correctness
and totality, batch scans, seven-pairs bounds, and the thirteen-orphans maximum.
It also checks the capacity-model correspondence, the R2 acceptance proofs, and
the general seven-pairs and thirteen-orphans formula correctness.
The overall calculation's correctness, totality, completion, and abstract-model
agreement are checked as well.
The signed 37-kind validator, normalization guarantees, and rejection regressions
are included in the same checks.
Existing `native_decide` dependencies remain permitted; ordinary warnings are
not treated as errors. Add new exit theorems to this check list when extending
the proof surface.

## Development container

The development container includes Lean 4 and mathlib and is limited to 2 CPUs.
Lean 4 and mathlib are both pinned to `v4.35.0`.
The development image installs the version from [`lean-toolchain`](lean-toolchain)
at build time. Rebuild the image when the pin changes; new containers from the
same image do not download Lean again. For a plain Docker build, run
`docker build -f .devcontainer/dev/Dockerfile -t mahjong-shanten-calculation-dev .` from the
repository root.
Only the imported mathlib modules and their transitive dependencies are loaded
and their prebuilt cache is fetched when the container is created. The Lean
proofs use finite sets, multisets, natural numbers, and integers rather than
the full `Mathlib` import (including real analysis). Keep mathlib imports
specific when adding proofs. The `dev` configuration mounts the host's
`~/.cache/mathlib` at
`/home/vscode/.cache/mathlib`, so the downloaded mathlib cache is reused when
the container is rebuilt or recreated. Set `MATHLIB_CACHE_DIR` in
`devcontainer.json` if you use a different host cache location.
The container sets `LEAN_NUM_THREADS=2` to match its CPU limit.
It also sets `MATHLIB_NO_CACHE_ON_UPDATE=1` to prevent `lake update` from
automatically fetching all of mathlib. After updating dependencies or adding
imports, fetch only the required cache with:

```sh
lake exe cache get $(find Shanten ../mahjong-domain-core/MahjongDomain -name '*.lean' \
  -exec sed -n 's/^\(public \)\?import \(Mathlib\..*\)$/\2/p' {} + | sort -u)
```

Build the Lean project in `dev` with:

```sh
lake build
```

`Shanten` is the default build target; `lake build Shanten` is equivalent.

### Lean proof layout

[Shanten/Capacity.lean](./Shanten/Capacity.lean) is the staged, capacity-aware
model under `Shanten.Capacity`. Fixed meld contents, including all four kan
tiles, constrain standing counts, completion targets, draws, and exchanges.
Its [acceptance proofs](./Shanten/Capacity/Examples.lean) distinguish the review's
A/B inputs and establish exact shanten values 1 and 0, not just reachable bounds.
For valid hands without fixed melds, its specification agrees with the existing
abstract specification. With fixed melds, abstraction only provides a lower
bound when both values exist.

`Shanten.Capacity.generalMentsuHandMinimumSearch fixed hand` reuses the existing
block-search states, filters completed targets against fixed-tile capacity, and
computes the minimum over the remaining targets. Correctness, totality, and an
optimal-state witness are proved for both `IsThirteenTileEquivalentHand fixed hand`
and `IsFourteenTileEquivalentHand fixed hand`.
The A/B acceptance proofs also compute the search results as `some 1` and `some 0`.
For thirteen-tile-equivalent hands without fixed melds, results agree with the
original abstract search, which remains available as
`Shanten.generalMentsuHandMinimumSearch` for compatibility.

For fourteen-tile-equivalent hands, completion returns `some (-1)`. For a
noncomplete hand, the same search result equals `minimumDiscardSearch`: the
minimum thirteen-tile result over tile kinds actually present in the standing
hand. `optimalDiscards` enumerates all attaining discards; it is nonempty for
valid noncomplete fourteen-tile-equivalent hands. Check completion before using
discard recommendations: discarding from a completed hand loses the `-1` value.
Discards preserve fixed meld contents and capacity validity.

[Shanten/SevenPairsAndThirteenOrphans.lean](./Shanten/SevenPairsAndThirteenOrphans.lean) proves that the computable formulas
`sevenPairsShanten` and `kokushiShanten` equal the minimum completion distance
minus one for every valid concealed thirteen- or fourteen-tile hand.
Seven pairs counts a quad as one pair kind and accounts for missing distinct
kinds; thirteen orphans counts pairs only among terminal and honor kinds.
[Shanten/Capacity/SevenPairsAndThirteenOrphans.lean](./Shanten/Capacity/SevenPairsAndThirteenOrphans.lean) exposes
`sevenPairsSearch hand` and `thirteenOrphansSearch hand`. They return `some value`
exactly for the corresponding capacity-aware specification on valid
thirteen- or fourteen-tile-equivalent inputs, and `none` exactly when fixed
melds make the shape inapplicable (including ankan).
As with mentsu search, input validation is a separate prerequisite; these are
not validators for arbitrary hands.

[Shanten/Capacity/Overall.lean](./Shanten/Capacity/Overall.lean) exposes
`shapeSearch fixed hand shape` and `overallMinimumSearch fixed hand`.
The latter takes the minimum of the applicable shape results, omitting `none`
rather than treating it as zero. For valid thirteen- or fourteen-tile-equivalent
inputs, it always returns a unique `some value`, exactly characterized by the
calculator-independent `Capacity.IsOverallShanten` attained-minimum predicate.
The result is at least `-1`, and equals `-1` exactly when any shape is complete.
With fixed melds it reduces to mentsu search; without fixed melds it agrees with
the original abstract `OverallShanten` specification.
Input validation remains a separate prerequisite, and the underlying mentsu
enumeration is not optimized. See the [Lean source structure](./docs/SHANTEN_LEAN_STRUCTURE.md).

[Shanten/Input37.lean](./Shanten/Input37.lean) is the Lean-only input layer under
`Shanten.Input37`. Its standing and meld counts use Core's `Tile37SignedCounts`
(`Tile37 → Int`), preserving signed values and red-five identity. The numeric
`Int37Index` remains the stable boundary index for decoding inputs and reporting
the first invalid slot; tile-kind operations use `Tile37` directly.
`normalizeTile37SignedCounts` provides the shared signed normalization and its
linearity, total-preservation, and capacity properties.
`Input` contains standing counts and a list of
`MeldInput` records with a kind string and all physical tiles.
The Lean model uses Core's tile kinds, counts, pair tiles, and mentsu candidates
directly. Fixed kan occupancy remains separate from standing tile counts.
`validateAndNormalize` returns `Except ValidationError NormalizedInput`.
It rejects negative counts in each source field, combined physical-copy
capacity violations, more than four melds, inconsistent standing size, and
malformed or unknown meld kinds. Errors identify the offending tile or meld
index where applicable. Red/ordinary-five capacities are checked before merging;
a normalized four-copy check alone cannot detect two red fives or four ordinary
fives. Invalid inputs return no normalized result.

Successful validation preserves standing tile count, fixed-set count, and every
fixed tile (all four tiles of a kan), and supplies the existing capacity-aware
thirteen- or fourteen-tile-equivalent calculator prerequisites.
Linear integer normalization preserves total counts; conversion to natural
counts requires nonnegativity. Two accepted inputs with the same normalized
standing counts, meld kinds, and normalized meld contents produce identical
normalized hands and overall values, even if red identity is redistributed.

[Shanten/MentsuHand.lean](./Shanten/MentsuHand.lean) is the stable import for
mentsu-hand proofs. Its implementation is split under
[Shanten/MentsuHand/](./Shanten/MentsuHand/): shared models at the top level,
tile-order decomposition scans in `Scan/`, completion searches and their
correctness proofs in `Search/`, and regression proofs in `Examples.lean`.
The former `GeneralMentsuHand.lean` is now
[Search/BlockSearch.lean](./Shanten/MentsuHand/Search/BlockSearch.lean);
public definition and theorem names are unchanged.

[Shanten/SevenPairs.lean](./Shanten/SevenPairs.lean) is the stable import for
seven-pairs proofs. Its implementation is split under
[Shanten/SevenPairs/](./Shanten/SevenPairs/) into basic targets, counting lemmas,
completion, one-step exchange strategies, and reachability.
Shape-independent deficits, exchanges, and fixed-target reachability proofs live in
[Shanten/Exchange.lean](./Shanten/Exchange.lean).
Seven-pairs names now distinguish tenpai targets from completion counts and
pair-preserving discards from other discards; see the
[layout and rename map](./docs/SHANTEN_LEAN_STRUCTURE.md).

[Shanten/ThirteenOrphans.lean](./Shanten/ThirteenOrphans.lean) proves that the
maximum thirteen-orphans shanten number on valid concealed thirteen-tile hands is
exactly 13, using the completion-distance specification. Every such hand has a
finite value at most 13, and `kokushiWorstCase` attains 13.
See the [module map](./docs/SHANTEN_LEAN_STRUCTURE.md)
for responsibilities and a suggested reading order.
