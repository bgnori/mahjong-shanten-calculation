module

public import Shanten.Experimental.SuitDP
import Std.Data.HashMap.Lemmas

@[expose] public section

/-! Experimental per-batch memoization of complete suit-local results. -/

namespace Shanten.Experimental.CachedSuitDP

open MahjongDomain Shanten.Capacity Shanten.Experimental.SuitDP

structure Key where
  held : List Nat
  occupied : List Nat
  sequences : Bool
  maxMelds : Nat
  deriving BEq, ReflBEq, LawfulBEq, Hashable

structure Cache where
  entries : Std.HashMap Key (Array (Option Nat)) := {}
  hits : Nat := 0
  misses : Nat := 0

@[inline] def Key.ofLocal (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (sequences : Bool) (maxMelds : Nat) : Key :=
  ⟨tiles.map hand.counts, tiles.map occupied.count, sequences, maxMelds⟩

private theorem scanFrontier_eq_of_counts (hand otherHand : Hand)
    (occupied otherOccupied : Multiset Tile) (allowed : Nat → Bool) (maxMelds : Nat)
    (tiles otherTiles : List Tile) (position : Nat) (frontier : Frontier)
    (held : tiles.map hand.counts = otherTiles.map otherHand.counts)
    (fixed : tiles.map occupied.count = otherTiles.map otherOccupied.count) :
    scanFrontier hand occupied (fun pos _ => allowed pos) maxMelds tiles position frontier =
      scanFrontier otherHand otherOccupied (fun pos _ => allowed pos) maxMelds
        otherTiles position frontier := by
  induction tiles generalizing otherTiles position frontier with
  | nil => cases otherTiles <;> simp_all [scanFrontier]
  | cons tile rest ih =>
    cases otherTiles with
    | nil => simp at held
    | cons otherTile otherRest =>
      simp only [List.map_cons, List.cons.injEq] at held fixed
      simp only [scanFrontier, held.1, fixed.1]
      exact ih otherRest _ _ held.2 fixed.2

/-- The cache key includes every input observed by the local DP. Tile names and
    counts outside the region do not affect the result. -/
theorem localCosts_eq_of_key {hand otherHand : Hand} {occupied otherOccupied : Multiset Tile}
    {tiles otherTiles : List Tile} {sequences otherSequences : Bool} {maxMelds otherMaxMelds : Nat}
    (keyEq : Key.ofLocal hand occupied tiles sequences maxMelds =
      Key.ofLocal otherHand otherOccupied otherTiles otherSequences otherMaxMelds) :
    localCosts hand occupied tiles sequences maxMelds =
      localCosts otherHand otherOccupied otherTiles otherSequences otherMaxMelds := by
  have held := congrArg Key.held keyEq
  have fixed := congrArg Key.occupied keyEq
  have hs : sequences = otherSequences := congrArg Key.sequences keyEq
  have hm : maxMelds = otherMaxMelds := congrArg Key.maxMelds keyEq
  have hl : tiles.length = otherTiles.length := by simpa [Key.ofLocal] using congrArg List.length held
  subst otherSequences otherMaxMelds
  unfold localCosts scanCosts
  rw [← hl]
  rw [scanFrontier_eq_of_counts hand otherHand occupied otherOccupied
    (fun pos => sequences && pos + 2 < tiles.length) maxMelds tiles otherTiles 0 Frontier.initial
    held fixed]

/-- Every entry is correct for any local scan that produces its key. -/
def Cache.Sound (cache : Cache) : Prop :=
  ∀ hand occupied tiles sequences maxMelds costs,
    cache.entries[Key.ofLocal hand occupied tiles sequences maxMelds]? = some costs →
    costs = localCosts hand occupied tiles sequences maxMelds

theorem Cache.empty_sound : ({} : Cache).Sound := by
  intro hand occupied tiles sequences maxMelds costs h
  simp at h

def localCostsCached (cache : Cache) (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (sequences : Bool) (maxMelds : Nat) :
    Cache × Array (Option Nat) := Id.run do
  let key := Key.ofLocal hand occupied tiles sequences maxMelds
  if let some costs := cache.entries[key]? then
    return ({ cache with hits := cache.hits + 1 }, costs)
  let costs := localCosts hand occupied tiles sequences maxMelds
  return ({ cache with entries := cache.entries.insert key costs,
                       misses := cache.misses + 1 }, costs)

theorem localCostsCached_sound (cache : Cache) (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (sequences : Bool) (maxMelds : Nat) (sound : cache.Sound) :
    let result := localCostsCached cache hand occupied tiles sequences maxMelds
    result.1.Sound ∧ result.2 = localCosts hand occupied tiles sequences maxMelds := by
  dsimp only
  unfold localCostsCached
  cases hHit : cache.entries[Key.ofLocal hand occupied tiles sequences maxMelds]? with
  | some costs =>
    simp only [hHit, Id.run, pure]
    exact ⟨sound, sound hand occupied tiles sequences maxMelds costs hHit⟩
  | none =>
    simp only [hHit, Id.run, pure]
    refine ⟨?_, trivial⟩
    intro h o ts s m costs hit
    change (cache.entries.insert (Key.ofLocal hand occupied tiles sequences maxMelds)
      (localCosts hand occupied tiles sequences maxMelds))[Key.ofLocal h o ts s m]? = some costs at hit
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i he
      exact (Option.some.inj hit).symm.trans (localCosts_eq_of_key (beq_iff_eq.mp he))
    · exact sound h o ts s m costs hit

/-- Experimental memoized search; start with an empty cache and thread the returned cache. -/
def minimumSearch (cache : Cache) (fixed : List FixedMeld) (hand : Hand) :
    Cache × Option Int := Id.run do
  let maxMelds := 4 - hand.fixedMelds
  let occupied := fixedTiles fixed
  let mut cache := cache
  let mut total : Array (Option Nat) := Array.replicate 10 none
  total := total.set! 0 (some 0)
  for suit in Suit.all do
    let tiles := List.ofFn fun rank : Rank => Tile.suited suit rank
    let (nextCache, costs) := localCostsCached cache hand occupied tiles true maxMelds
    cache := nextCache
    total := combine total costs maxMelds
  let honors := List.ofFn fun rank : Honor => Tile.honor rank
  let (nextCache, costs) := localCostsCached cache hand occupied honors false maxMelds
  total := combine total costs maxMelds
  return (nextCache, (total[maxMelds * 2 + 1]!).map fun missing => (missing : Int) - 1)

private def combineCachedRegion (hand : Hand) (occupied : Multiset Tile) (maxMelds : Nat)
    (state : Cache × Array (Option Nat)) (region : List Tile × Bool) :
    Cache × Array (Option Nat) :=
  let result := localCostsCached state.1 hand occupied region.1 region.2 maxMelds
  (result.1, combine state.2 result.2 maxMelds)

private def combineRegion (hand : Hand) (occupied : Multiset Tile) (maxMelds : Nat)
    (table : Array (Option Nat)) (region : List Tile × Bool) : Array (Option Nat) :=
  combine table (localCosts hand occupied region.1 region.2 maxMelds) maxMelds

private theorem combineCachedRegions_sound (hand : Hand) (occupied : Multiset Tile) (maxMelds : Nat)
    (regions : List (List Tile × Bool)) (state : Cache × Array (Option Nat))
    (sound : state.1.Sound) :
    let result := regions.foldl (combineCachedRegion hand occupied maxMelds) state
    result.1.Sound ∧ result.2 = regions.foldl (combineRegion hand occupied maxMelds) state.2 := by
  induction regions generalizing state with
  | nil => exact ⟨sound, rfl⟩
  | cons region rest ih =>
    have hStep := localCostsCached_sound state.1 hand occupied region.1 region.2 maxMelds sound
    have h := ih (combineCachedRegion hand occupied maxMelds state region) hStep.1
    simp only [List.foldl_cons]
    refine ⟨h.1, h.2.trans ?_⟩
    exact congrArg (fun costs => rest.foldl (combineRegion hand occupied maxMelds)
      (combine state.2 costs maxMelds)) hStep.2

/-- A search preserves the cache invariant and returns the exact uncached result. -/
theorem minimumSearch_sound (cache : Cache) (fixed : List FixedMeld) (hand : Hand)
    (sound : cache.Sound) :
    (minimumSearch cache fixed hand).1.Sound ∧
      (minimumSearch cache fixed hand).2 = SuitDP.minimumSearch fixed hand := by
  let maxMelds := 4 - hand.fixedMelds
  let occupied := fixedTiles fixed
  let initial := (Array.replicate 10 (none : Option Nat)).set! 0 (some 0)
  let regions := (Suit.all.map fun suit =>
    (List.ofFn (fun rank : Rank => Tile.suited suit rank), true)) ++
    [(List.ofFn fun rank : Honor => Tile.honor rank, false)]
  let result := regions.foldl (combineCachedRegion hand occupied maxMelds) (cache, initial)
  let uncached := regions.foldl (combineRegion hand occupied maxMelds) initial
  have h : result.1.Sound ∧ result.2 = uncached :=
    combineCachedRegions_sound hand occupied maxMelds regions (cache, initial) sound
  have hc : minimumSearch cache fixed hand =
      (result.1, result.2[maxMelds * 2 + 1]!.map fun missing => (missing : Int) - 1) := rfl
  have hu : SuitDP.minimumSearch fixed hand =
      uncached[maxMelds * 2 + 1]!.map (fun missing => (missing : Int) - 1) := rfl
  rw [hc, hu]
  exact ⟨h.1, by rw [h.2]⟩

end Shanten.Experimental.CachedSuitDP
