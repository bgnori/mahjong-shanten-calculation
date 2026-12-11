module

public import Shanten.Experimental.SuitDP

@[expose] public section

namespace Shanten.Experimental.SuitDP

open MahjongDomain

/-- A positional completion target. Each rank contributes its starts, triplet and head.
    The incoming carry accounts for starts at the two preceding ranks. The meld and head
    indices count only placements in the remaining ranks, not the incoming carry. -/
inductive LocalTarget (hand : Hand) (occupied : Multiset Tile)
    (canStart : Nat → Tile → Bool) :
    (tiles : List Tile) → (position previous older melds heads missing : Nat) → Prop
  | nil : LocalTarget hand occupied canStart [] position 0 0 0 0 0
  | cons {tile rest position previous older melds heads missing starts triplet head}
      (hStart : canStart position tile = false → starts = 0)
      (hTriplet : triplet ≤ 1)
      (hCapacity : starts + previous + older + 3 * triplet + 2 * head +
        occupied.count tile ≤ copiesPerTile)
      (tail : LocalTarget hand occupied canStart rest (position + 1) starts previous
        melds heads missing) :
      LocalTarget hand occupied canStart (tile :: rest) position previous older
        (starts + triplet + melds) (head + heads)
        ((starts + previous + older + 3 * triplet + 2 * head - hand.counts tile) + missing)

/-- A finished scan is exactly a positional target added to an initial reachable prefix.
    Bounds on the final totals imply the corresponding bounds at every prefix. -/
theorem scanReachable_iff_localTarget (hand : Hand) (occupied : Multiset Tile)
    (canStart : Nat → Tile → Bool) (maxMelds : Nat) (tiles : List Tile)
    (position melds heads total : Nat) (reachable : StateKey → Nat → Prop)
    (hMelds : melds ≤ maxMelds) (hHeads : heads ≤ 1) :
    scanReachable hand occupied canStart maxMelds tiles position reachable
      ⟨melds, heads, 0, 0⟩ total ↔
    ∃ initial cost addedMelds addedHeads missing,
      reachable initial cost ∧
      LocalTarget hand occupied canStart tiles position initial.previous initial.older
        addedMelds addedHeads missing ∧
      initial.melds + addedMelds = melds ∧ initial.pair + addedHeads = heads ∧
      cost + missing = total := by
  induction tiles generalizing position reachable with
  | nil =>
    simp only [scanReachable]
    constructor
    · intro h
      exact ⟨⟨melds, heads, 0, 0⟩, total, 0, 0, 0, h, .nil, by simp, by simp, by simp⟩
    · rintro ⟨⟨m, p, prev, old⟩, cost, _, _, _, h, target, hm, hp, hc⟩
      cases target
      simp_all
  | cons tile rest ih =>
    rw [scanReachable, ih]
    constructor
    · rintro ⟨next, nextCost, addedMelds, addedHeads, missing,
        ⟨initial, choice, cost, hCost, hLegal, rfl, rfl⟩, tail, hm, hp, hc⟩
      refine ⟨initial, cost, choice.starts + choice.triplet + addedMelds,
        choice.head + addedHeads, (choice.targetCount initial - hand.counts tile) + missing,
        hCost, .cons hLegal.1 hLegal.2.1 hLegal.2.2.2.2 tail, ?_, ?_, ?_⟩
      · simp only [Choice.nextKey] at hm
        omega
      · simp only [Choice.nextKey] at hp
        omega
      · omega
    · rintro ⟨initial, cost, addedMelds, addedHeads, missing, hCost, target, hm, hp, hc⟩
      cases target with
      | cons hStart hTriplet hCapacity tail =>
        rename_i tailMelds tailHeads tailMissing starts triplet head
        let choice : Choice := ⟨starts, triplet, head⟩
        have hLegal : choice.Legal initial (occupied.count tile) maxMelds (canStart position tile) :=
          ⟨hStart, hTriplet, by simp only [Choice.nextKey, choice]; omega,
            by simp only [Choice.nextKey, choice]; omega, hCapacity⟩
        refine ⟨choice.nextKey initial, cost + (choice.targetCount initial - hand.counts tile),
          tailMelds, tailHeads, tailMissing, ⟨initial, choice, cost, hCost, hLegal, rfl, rfl⟩,
          tail, ?_, ?_, ?_⟩ <;>
          simp only [Choice.nextKey, Choice.targetCount, choice] <;> omega

theorem localCosts_positional_minimum (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (sequences : Bool) (maxMelds melds heads : Nat)
    (hMax : maxMelds ≤ 4) (hMelds : melds ≤ maxMelds) (hHeads : heads ≤ 1) :
    IsMinimumCost
      (LocalTarget hand occupied (fun position _ => sequences && position + 2 < tiles.length)
        tiles 0 0 0 melds heads)
      (localCosts hand occupied tiles sequences maxMelds)[melds * 2 + heads]! := by
  let allowed : Nat → Tile → Bool :=
    fun position _ => sequences && position + 2 < tiles.length
  have hEq :
      scanReachable hand occupied allowed maxMelds tiles 0
        (fun key cost => (key, cost) = (startKey, 0)) ⟨melds, heads, 0, 0⟩ =
      LocalTarget hand occupied allowed tiles 0 0 0 melds heads := by
    funext total
    apply propext
    rw [scanReachable_iff_localTarget _ _ _ _ _ _ _ _ _ _ hMelds hHeads]
    constructor
    · rintro ⟨initial, cost, m, p, d, he, target, hm, hp, hc⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simpa [startKey, ← hm, ← hp, ← hc] using target
    · intro h
      exact ⟨startKey, 0, melds, heads, total, rfl, h, by simp [startKey],
        by simp [startKey], by simp⟩
  change IsMinimumCost (LocalTarget hand occupied allowed tiles 0 0 0 melds heads) _
  rw [← hEq]
  exact scanCosts_minimum hand occupied tiles allowed maxMelds melds heads hMax hMelds hHeads

/-- On a scan of distinct tile kinds, positional demands give an actual tile multiset,
    with the same deficit as the capacity-aware search. -/
theorem LocalTarget.materialize {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tiles : List Tile} {position previous older melds heads missing : Nat}
    (h : LocalTarget hand occupied canStart tiles position previous older melds heads missing)
    (distinct : tiles.Nodup) :
    ∃ target : Multiset Tile,
      (∀ tile, tile ∉ tiles → target.count tile = 0) ∧
      (∀ tile ∈ tiles, target.count tile + occupied.count tile ≤ copiesPerTile) ∧
      target.card = 3 * melds + 2 * heads + 2 * previous + older ∧
      countDeficit hand.counts (TileCounts.ofMultiset target) = missing := by
  induction h with
  | nil => exact ⟨0, by simp, by simp, by simp, by simp [countDeficit, TileCounts.ofMultiset]⟩
  | @cons tile rest position previous older melds heads missing starts triplet head
      hStart hTriplet hCapacity tail ih =>
    have hn := List.nodup_cons.mp distinct
    obtain ⟨target, hAbsent, hCapacityRest, hCard, hMissing⟩ := ih hn.2
    let n := starts + previous + older + 3 * triplet + 2 * head
    let full := Multiset.replicate n tile + target
    have hCount (t : Tile) : full.count t = (if t = tile then n else 0) + target.count t := by
      simp [full, Multiset.count_replicate, eq_comm]
    refine ⟨full, ?_, ?_, ?_, ?_⟩
    · intro t hNotMem
      simp only [List.mem_cons, not_or] at hNotMem
      simp [hCount, hNotMem.1, hAbsent t hNotMem.2]
    · intro t hMem
      by_cases ht : t = tile
      · subst t
        simpa [hCount, hAbsent tile hn.1, n] using hCapacity
      · have hm : t ∈ rest := by simpa [ht] using hMem
        simpa [hCount, ht] using hCapacityRest t hm
    · simp only [full, Multiset.card_add, Multiset.card_replicate, hCard, n]
      omega
    · have pointwise (t : Tile) : full.count t - hand.counts t =
          (if t = tile then n - hand.counts tile else 0) + (target.count t - hand.counts t) := by
        by_cases ht : t = tile
        · subst t
          simp [hCount, hAbsent tile hn.1]
        · simp [hCount, ht]
      calc
        countDeficit hand.counts (TileCounts.ofMultiset full) =
            (n - hand.counts tile) + countDeficit hand.counts (TileCounts.ofMultiset target) := by
          simp only [countDeficit, TileCounts.ofMultiset, pointwise, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        _ = _ := by rw [hMissing]

end Shanten.Experimental.SuitDP
