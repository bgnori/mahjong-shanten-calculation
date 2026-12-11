module

public import Shanten.Experimental.SuitDP

@[expose] public section

namespace Shanten.Experimental.SuitDP

open MahjongDomain

/-- A positional completion target. Each rank contributes its starts, triplet and head.
    The incoming carry accounts for starts at the two preceding ranks. The meld and head
    indices count only placements in the remaining ranks, not the incoming carry.
    The multiset index records the exact tile demands, including incoming carry. -/
inductive LocalTarget (hand : Hand) (occupied : Multiset Tile)
    (canStart : Nat → Tile → Bool) :
    (tiles : List Tile) → (position previous older melds heads missing : Nat) →
      (target : Multiset Tile) → Prop
  | nil : LocalTarget hand occupied canStart [] position 0 0 0 0 0 0
  | cons {tile rest position previous older melds heads missing starts triplet head target}
      (hStart : canStart position tile = false → starts = 0)
      (hTriplet : triplet ≤ 1)
      (hCapacity : starts + previous + older + 3 * triplet + 2 * head +
        occupied.count tile ≤ copiesPerTile)
      (tail : LocalTarget hand occupied canStart rest (position + 1) starts previous
        melds heads missing target) :
      LocalTarget hand occupied canStart (tile :: rest) position previous older
        (starts + triplet + melds) (head + heads)
        ((starts + previous + older + 3 * triplet + 2 * head - hand.counts tile) + missing)
        (Multiset.replicate (starts + previous + older + 3 * triplet + 2 * head) tile + target)

theorem LocalTarget.nil_indices {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {position previous older melds heads missing : Nat}
    {target : Multiset Tile}
    (h : LocalTarget hand occupied canStart [] position previous older melds heads missing target) :
    previous = 0 ∧ older = 0 ∧ melds = 0 ∧ heads = 0 ∧ missing = 0 := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem LocalTarget.singleton_previous_eq_zero {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tile : Tile}
    {position previous older melds heads missing : Nat}
    {target : Multiset Tile}
    (h : LocalTarget hand occupied canStart [tile] position previous older melds heads missing target) :
    previous = 0 := by
  cases h with
  | cons hStart hTriplet hCapacity tail =>
      cases tail
      rfl

/-- A finished scan is exactly a positional target added to an initial reachable prefix.
    Bounds on the final totals imply the corresponding bounds at every prefix. -/
theorem scanReachable_iff_localTarget (hand : Hand) (occupied : Multiset Tile)
    (canStart : Nat → Tile → Bool) (maxMelds : Nat) (tiles : List Tile)
    (position melds heads total : Nat) (reachable : StateKey → Nat → Prop)
    (hMelds : melds ≤ maxMelds) (hHeads : heads ≤ 1) :
    scanReachable hand occupied canStart maxMelds tiles position reachable
      ⟨melds, heads, 0, 0⟩ total ↔
    ∃ initial cost addedMelds addedHeads missing target,
      reachable initial cost ∧
      LocalTarget hand occupied canStart tiles position initial.previous initial.older
        addedMelds addedHeads missing target ∧
      initial.melds + addedMelds = melds ∧ initial.pair + addedHeads = heads ∧
      cost + missing = total := by
  induction tiles generalizing position reachable with
  | nil =>
    simp only [scanReachable]
    constructor
    · intro h
      exact ⟨⟨melds, heads, 0, 0⟩, total, 0, 0, 0, 0, h, .nil, by simp, by simp, by simp⟩
    · rintro ⟨⟨m, p, prev, old⟩, cost, _, _, _, _, h, target, hm, hp, hc⟩
      cases target
      simp_all
  | cons tile rest ih =>
    rw [scanReachable, ih]
    constructor
    · rintro ⟨next, nextCost, addedMelds, addedHeads, missing, target,
        ⟨initial, choice, cost, hCost, hLegal, rfl, rfl⟩, tail, hm, hp, hc⟩
      refine ⟨initial, cost, choice.starts + choice.triplet + addedMelds,
        choice.head + addedHeads, (choice.targetCount initial - hand.counts tile) + missing,
        _, hCost, .cons hLegal.1 hLegal.2.1 hLegal.2.2.2.2 tail, ?_, ?_, ?_⟩
      · simp only [Choice.nextKey] at hm
        omega
      · simp only [Choice.nextKey] at hp
        omega
      · omega
    · rintro ⟨initial, cost, addedMelds, addedHeads, missing, _, hCost, target, hm, hp, hc⟩
      cases target with
      | cons hStart hTriplet hCapacity tail =>
        rename_i tailMelds tailHeads tailMissing starts triplet head tailTarget
        let choice : Choice := ⟨starts, triplet, head⟩
        have hLegal : choice.Legal initial (occupied.count tile) maxMelds (canStart position tile) :=
          ⟨hStart, hTriplet, by simp only [Choice.nextKey, choice]; omega,
            by simp only [Choice.nextKey, choice]; omega, hCapacity⟩
        refine ⟨choice.nextKey initial, cost + (choice.targetCount initial - hand.counts tile),
          tailMelds, tailHeads, tailMissing, tailTarget,
          ⟨initial, choice, cost, hCost, hLegal, rfl, rfl⟩,
          tail, ?_, ?_, ?_⟩ <;>
          simp only [Choice.nextKey, Choice.targetCount, choice] <;> omega

theorem localCosts_positional_minimum (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (sequences : Bool) (maxMelds melds heads : Nat)
    (hMax : maxMelds ≤ 4) (hMelds : melds ≤ maxMelds) (hHeads : heads ≤ 1) :
    IsMinimumCost
      (fun missing => ∃ target,
        LocalTarget hand occupied (fun position _ => sequences && position + 2 < tiles.length)
          tiles 0 0 0 melds heads missing target)
      (localCosts hand occupied tiles sequences maxMelds)[melds * 2 + heads]! := by
  let allowed : Nat → Tile → Bool :=
    fun position _ => sequences && position + 2 < tiles.length
  have hEq :
      scanReachable hand occupied allowed maxMelds tiles 0
        (fun key cost => (key, cost) = (startKey, 0)) ⟨melds, heads, 0, 0⟩ =
      (fun missing => ∃ target, LocalTarget hand occupied allowed tiles 0 0 0 melds heads
        missing target) := by
    funext total
    apply propext
    rw [scanReachable_iff_localTarget _ _ _ _ _ _ _ _ _ _ hMelds hHeads]
    constructor
    · rintro ⟨initial, cost, m, p, d, target, he, hTarget, hm, hp, hc⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨target, by simpa [startKey, ← hm, ← hp, ← hc] using hTarget⟩
    · rintro ⟨target, h⟩
      exact ⟨startKey, 0, melds, heads, total, target, rfl, h, by simp [startKey],
        by simp [startKey], by simp⟩
  change IsMinimumCost (fun missing => ∃ target,
    LocalTarget hand occupied allowed tiles 0 0 0 melds heads missing target) _
  rw [← hEq]
  exact scanCosts_minimum hand occupied tiles allowed maxMelds melds heads hMax hMelds hHeads

/-- The exact positional multiset obeys capacity and has the deficit accumulated
    by the scan, provided tile kinds are distinct. -/
theorem LocalTarget.materialize {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tiles : List Tile}
    {position previous older melds heads missing : Nat} {target : Multiset Tile}
    (h : LocalTarget hand occupied canStart tiles position previous older melds heads missing target)
    (distinct : tiles.Nodup) :
    (∀ tile, tile ∉ tiles → target.count tile = 0) ∧
    (∀ tile ∈ tiles, target.count tile + occupied.count tile ≤ copiesPerTile) ∧
    target.card = 3 * melds + 2 * heads + 2 * previous + older ∧
    countDeficit hand.counts (TileCounts.ofMultiset target) = missing := by
  induction h with
  | nil => exact ⟨by simp, by simp, by simp, by simp [countDeficit, TileCounts.ofMultiset]⟩
  | @cons tile rest position previous older melds heads missing starts triplet head target
      hStart hTriplet hCapacity tail ih =>
    have hn := List.nodup_cons.mp distinct
    obtain ⟨hAbsent, hCapacityRest, hCard, hMissing⟩ := ih hn.2
    let n := starts + previous + older + 3 * triplet + 2 * head
    let full := Multiset.replicate n tile + target
    have hCount (t : Tile) : full.count t = (if t = tile then n else 0) + target.count t := by
      simp [full, Multiset.count_replicate, eq_comm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t hNotMem
      simp only [List.mem_cons, not_or] at hNotMem
      change full.count t = 0
      simp [hCount, hNotMem.1, hAbsent t hNotMem.2]
    · intro t hMem
      change full.count t + occupied.count t ≤ copiesPerTile
      by_cases ht : t = tile
      · subst t
        simpa [hCount, hAbsent tile hn.1, n] using hCapacity
      · have hm : t ∈ rest := by simpa [ht] using hMem
        simpa [hCount, ht] using hCapacityRest t hm
    · simp only [Multiset.card_add, Multiset.card_replicate, hCard]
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

private theorem candidateTiles_append (left right : List MentsuCandidate) :
    MentsuCandidateList.tiles (left ++ right) =
      MentsuCandidateList.tiles left + MentsuCandidateList.tiles right := by
  induction left with
  | nil => simp [MentsuCandidateList.tiles]
  | cons candidate rest ih => simp [MentsuCandidateList.tiles, ih, Multiset.add_assoc]

private theorem tripletCandidates_tiles (tile : Tile) (count : Nat) (hcount : count ≤ 1) :
    MentsuCandidateList.tiles (List.replicate count (.koutsu tile)) =
      Multiset.replicate (3 * count) tile := by
  cases count with
  | zero => rfl
  | succ count =>
      have : count = 0 := by omega
      subst count
      simp [MentsuCandidateList.tiles, MentsuCandidate.tiles,
        MentsuCandidate.orderedTiles, Multiset.replicate]

theorem shuntsuTiles_eq_rankTiles (suit : Suit) (start : Fin 7) :
    Shuntsu.tiles ⟨suit, start⟩ =
      Multiset.replicate 1 (Tile.suited suit (ShuntsuStart.firstRank start)) +
      Multiset.replicate 1 (Tile.suited suit (ShuntsuStart.middleRank start)) +
      Multiset.replicate 1 (Tile.suited suit (ShuntsuStart.lastRank start)) := by
  ext tile
  change Multiset.count tile
      (Tile.suited suit (ShuntsuStart.firstRank start) ::ₘ
        Tile.suited suit (ShuntsuStart.middleRank start) ::ₘ
        Tile.suited suit (ShuntsuStart.lastRank start) ::ₘ 0) =
    Multiset.count tile
      (Multiset.replicate 1 (Tile.suited suit (ShuntsuStart.firstRank start)) +
        Multiset.replicate 1 (Tile.suited suit (ShuntsuStart.middleRank start)) +
        Multiset.replicate 1 (Tile.suited suit (ShuntsuStart.lastRank start)))
  simp [Multiset.count_cons]

theorem shuntsuCandidates_tiles (suit : Suit) (start : Fin 7) (count : Nat) :
    MentsuCandidateList.tiles (List.replicate count (.shuntsu ⟨suit, start⟩)) =
      Multiset.replicate count (Tile.suited suit (ShuntsuStart.firstRank start)) +
      Multiset.replicate count (Tile.suited suit (ShuntsuStart.middleRank start)) +
      Multiset.replicate count (Tile.suited suit (ShuntsuStart.lastRank start)) := by
  induction count with
  | zero => simp [MentsuCandidateList.tiles]
  | succ count ih =>
      rw [List.replicate_succ]
      change Shuntsu.tiles ⟨suit, start⟩ +
        MentsuCandidateList.tiles (List.replicate count (.shuntsu ⟨suit, start⟩)) = _
      rw [shuntsuTiles_eq_rankTiles, ih]
      simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_zero]
      simp only [← Multiset.singleton_add]
      ac_rfl

/-- A sequence start advances the two incoming carries by one rank. -/
theorem shuntsuCarry_step (suit : Suit) (start : Fin 7)
    (starts previous older : Nat) :
    MentsuCandidateList.tiles (List.replicate starts (.shuntsu ⟨suit, start⟩)) +
        Multiset.replicate (previous + older)
          (Tile.suited suit (ShuntsuStart.firstRank start)) +
        Multiset.replicate previous (Tile.suited suit (ShuntsuStart.middleRank start)) =
      Multiset.replicate (starts + previous + older)
          (Tile.suited suit (ShuntsuStart.firstRank start)) +
        Multiset.replicate (starts + previous)
          (Tile.suited suit (ShuntsuStart.middleRank start)) +
        Multiset.replicate starts (Tile.suited suit (ShuntsuStart.lastRank start)) := by
  rw [shuntsuCandidates_tiles]
  calc
    _ =
        (Multiset.replicate starts (Tile.suited suit (ShuntsuStart.firstRank start)) +
          Multiset.replicate (previous + older)
            (Tile.suited suit (ShuntsuStart.firstRank start))) +
          (Multiset.replicate starts (Tile.suited suit (ShuntsuStart.middleRank start)) +
            Multiset.replicate previous
              (Tile.suited suit (ShuntsuStart.middleRank start))) +
          Multiset.replicate starts
            (Tile.suited suit (ShuntsuStart.lastRank start)) := by
      ac_rfl
    _ = _ := by
      rw [← Multiset.replicate_add starts (previous + older)
          (Tile.suited suit (ShuntsuStart.firstRank start))]
      rw [← Multiset.replicate_add starts previous
          (Tile.suited suit (ShuntsuStart.middleRank start))]
      simp [Nat.add_assoc]

/-- One positional DP choice has the same tile multiset as its Core components
    plus the sequences carried into the next two ranks. -/
theorem localChoice_coreStep (suit : Suit) (start : Fin 7)
    (starts previous older triplet head : Nat)
    (hTriplet : triplet ≤ 1) (hHead : head ≤ 1) :
    MentsuCandidateList.tiles (List.replicate starts (.shuntsu ⟨suit, start⟩)) +
        MentsuCandidateList.tiles
          (List.replicate triplet (.koutsu (Tile.suited suit (ShuntsuStart.firstRank start))) ) +
        (if head = 1 then
          Pair.tiles ⟨Tile.suited suit (ShuntsuStart.firstRank start)⟩ else 0) +
        Multiset.replicate (previous + older)
          (Tile.suited suit (ShuntsuStart.firstRank start)) +
        Multiset.replicate previous (Tile.suited suit (ShuntsuStart.middleRank start)) =
      Multiset.replicate (starts + previous + older + 3 * triplet + 2 * head)
          (Tile.suited suit (ShuntsuStart.firstRank start)) +
        Multiset.replicate (starts + previous)
          (Tile.suited suit (ShuntsuStart.middleRank start)) +
        Multiset.replicate starts (Tile.suited suit (ShuntsuStart.lastRank start)) := by
  have hPair :
      (if head = 1 then
        Pair.tiles ⟨Tile.suited suit (ShuntsuStart.firstRank start)⟩ else 0) =
        Multiset.replicate (2 * head)
          (Tile.suited suit (ShuntsuStart.firstRank start)) := by
    cases head with
    | zero => simp
    | succ head =>
        have : head = 0 := by omega
        subst head
        simp [Pair.tiles_eq_replicate]
  calc
    _ =
        (MentsuCandidateList.tiles
            (List.replicate starts (.shuntsu ⟨suit, start⟩)) +
          Multiset.replicate (previous + older)
            (Tile.suited suit (ShuntsuStart.firstRank start)) +
          Multiset.replicate previous
            (Tile.suited suit (ShuntsuStart.middleRank start))) +
          MentsuCandidateList.tiles
            (List.replicate triplet
              (.koutsu (Tile.suited suit (ShuntsuStart.firstRank start)))) +
          (if head = 1 then
            Pair.tiles ⟨Tile.suited suit (ShuntsuStart.firstRank start)⟩ else 0) := by
      ac_rfl
    _ =
        (Multiset.replicate (starts + previous + older)
            (Tile.suited suit (ShuntsuStart.firstRank start)) +
          Multiset.replicate (starts + previous)
            (Tile.suited suit (ShuntsuStart.middleRank start)) +
          Multiset.replicate starts
            (Tile.suited suit (ShuntsuStart.lastRank start))) +
          Multiset.replicate (3 * triplet)
            (Tile.suited suit (ShuntsuStart.firstRank start)) +
          Multiset.replicate (2 * head)
            (Tile.suited suit (ShuntsuStart.firstRank start)) := by
      rw [shuntsuCarry_step,
        tripletCandidates_tiles (Tile.suited suit (ShuntsuStart.firstRank start))
          triplet hTriplet, hPair]
    _ =
        (Multiset.replicate (starts + previous + older)
            (Tile.suited suit (ShuntsuStart.firstRank start)) +
          Multiset.replicate (3 * triplet)
            (Tile.suited suit (ShuntsuStart.firstRank start))) +
          Multiset.replicate (2 * head)
            (Tile.suited suit (ShuntsuStart.firstRank start)) +
          Multiset.replicate (starts + previous)
            (Tile.suited suit (ShuntsuStart.middleRank start)) +
          Multiset.replicate starts
            (Tile.suited suit (ShuntsuStart.lastRank start)) := by
      ac_rfl
    _ = _ := by
      rw [← Multiset.replicate_add (starts + previous + older) (3 * triplet)
        (Tile.suited suit (ShuntsuStart.firstRank start))]
      rw [← Multiset.replicate_add
        (starts + previous + older + 3 * triplet) (2 * head)
        (Tile.suited suit (ShuntsuStart.firstRank start))]

/-- Tile multiset contributed by sequence starts before the current scan position. -/
def carryTiles : List Tile → Nat → Nat → Multiset Tile
  | [], _, _ => 0
  | [tile], previous, older => Multiset.replicate (previous + older) tile
  | tile :: next :: _, previous, older =>
      Multiset.replicate (previous + older) tile +
        Multiset.replicate previous next

theorem carryTiles_card_of_twoRanks (tiles : List Tile) (previous older : Nat)
    (hLength : 2 ≤ tiles.length) :
    (carryTiles tiles previous older).card = 2 * previous + older := by
  cases tiles with
  | nil => simp at hLength
  | cons tile rest =>
      cases rest with
      | nil => simp at hLength
      | cons next rest =>
          simp [carryTiles, Multiset.card_add, Multiset.card_replicate]
          omega

theorem carryTiles_singleton_eq_older {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tile : Tile}
    {position previous older melds heads missing : Nat}
    {target : Multiset Tile}
    (h : LocalTarget hand occupied canStart [tile] position previous older melds heads missing target) :
    carryTiles [tile] previous older = Multiset.replicate older tile := by
  have hPrevious := LocalTarget.singleton_previous_eq_zero h
  simp [carryTiles, hPrevious]

theorem carryTiles_card_of_localTarget {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tiles : List Tile}
    {position previous older melds heads missing : Nat}
    {target : Multiset Tile}
    (h : LocalTarget hand occupied canStart tiles position previous older melds heads missing target) :
    (carryTiles tiles previous older).card = 2 * previous + older := by
  cases tiles with
  | nil =>
      obtain ⟨hPrevious, hOlder, _, _, _⟩ := LocalTarget.nil_indices h
      simp [carryTiles, hPrevious, hOlder]
  | cons tile rest =>
      cases rest with
      | nil =>
          have hPrevious := LocalTarget.singleton_previous_eq_zero h
          simp [carryTiles, hPrevious]
      | cons next rest =>
          apply carryTiles_card_of_twoRanks
          simp

private theorem sequenceStep {tile : Tile} {rest : List Tile} {starts previous older : Nat}
    (geometry : starts ≠ 0 → ∃ seq : Shuntsu, ∃ suffix,
      tile :: rest = seq.orderedTiles ++ suffix) :
    ∃ seqs : List MentsuCandidate, seqs.length = starts ∧
      MentsuCandidateList.tiles seqs + carryTiles (tile :: rest) previous older =
        Multiset.replicate (starts + previous + older) tile + carryTiles rest starts previous := by
  by_cases hz : starts = 0
  · subst starts
    refine ⟨[], rfl, ?_⟩
    cases rest with
    | nil => simp [MentsuCandidateList.tiles, carryTiles]
    | cons next rest =>
      cases rest <;> simp [MentsuCandidateList.tiles, carryTiles]
  · obtain ⟨⟨suit, start⟩, suffix, h⟩ := geometry hz
    change tile :: rest = _ :: _ :: _ :: suffix at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    refine ⟨List.replicate starts (.shuntsu ⟨suit, start⟩), by simp, ?_⟩
    simpa only [carryTiles, Multiset.add_assoc] using
      shuntsuCarry_step suit start starts previous older

private theorem pairStep (tile : Tile) (pair : Option Pair) (head heads : Nat)
    (hHeads : head + heads ≤ 1) (hPair : pair.isSome = true ↔ heads = 1) :
    ∃ result : Option Pair, (result.isSome = true ↔ head + heads = 1) ∧
      result.elim 0 Pair.tiles = Multiset.replicate (2 * head) tile + pair.elim 0 Pair.tiles := by
  have hh : head = 0 ∨ head = 1 := by omega
  rcases hh with rfl | rfl
  · exact ⟨pair, by simpa using hPair, by simp⟩
  · have hz : heads = 0 := by omega
    cases pair with
    | none => exact ⟨some ⟨tile⟩, by simp [hz], by simp [Pair.tiles_eq_replicate]⟩
    | some pair => simp [hz] at hPair

private theorem LocalTarget.coreWithCarry {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tiles : List Tile}
    {position previous older melds heads missing : Nat}
    {target : Multiset Tile}
    (h : LocalTarget hand occupied canStart tiles position previous older melds heads missing target)
    (hHeads : heads ≤ 1)
    (geometry : ∀ offset tile rest, tiles.drop offset = tile :: rest →
      canStart (position + offset) tile = true →
      ∃ seq : Shuntsu, ∃ suffix, tile :: rest = seq.orderedTiles ++ suffix) :
    ∃ pair : Option Pair, ∃ candidates : List MentsuCandidate,
      candidates.length = melds ∧ (pair.isSome = true ↔ heads = 1) ∧
      pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates +
        carryTiles tiles previous older = target := by
  induction h with
  | nil =>
    exact ⟨none, [], rfl, by simp, by rfl⟩
  | @cons tile rest position previous older melds heads missing starts triplet head target
      hStart hTriplet hCapacity tail ih =>
    obtain ⟨pair, candidates, hLength, hPair, hRest⟩ :=
      ih (by omega) (fun offset t ts hd hs =>
        geometry (offset + 1) t ts (by simpa using hd) (by
          simpa only [Nat.add_assoc, Nat.add_comm 1 offset] using hs))
    obtain ⟨result, hResult, hResultTiles⟩ := pairStep tile pair head heads hHeads hPair
    obtain ⟨seqs, hSeqLength, hSeq⟩ := sequenceStep (tile := tile) (rest := rest)
      (starts := starts) (previous := previous) (older := older) (fun hz => by
        apply geometry 0 tile rest rfl
        cases hs : canStart position tile
        · exact (hz (hStart hs)).elim
        · simp)
    refine ⟨result, seqs ++ List.replicate triplet (.koutsu tile) ++ candidates,
      by simp [hSeqLength, hLength, Nat.add_assoc], hResult, ?_⟩
    have hTiles :
        result.elim 0 Pair.tiles +
            MentsuCandidateList.tiles (seqs ++ List.replicate triplet (.koutsu tile) ++ candidates) +
              carryTiles (tile :: rest) previous older =
          Multiset.replicate (starts + previous + older + 3 * triplet + 2 * head) tile +
            (pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates +
              carryTiles rest starts previous) := by
      simp only [candidateTiles_append, tripletCandidates_tiles tile triplet hTriplet,
        hResultTiles, Multiset.replicate_add (starts + previous + older + 3 * triplet),
        Multiset.replicate_add (starts + previous + older)]
      calc
        _ = (MentsuCandidateList.tiles seqs + carryTiles (tile :: rest) previous older) +
            (Multiset.replicate (3 * triplet) tile + Multiset.replicate (2 * head) tile +
              pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates) := by ac_rfl
        _ = _ := by rw [hSeq]; ac_rfl
    rw [hTiles, hRest]

/-- At zero incoming carry, the Core components themselves realize the positional
    target's support, physical capacity and deficit. -/
theorem LocalTarget.toCoreDecomposition {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tiles : List Tile}
    {position melds heads missing : Nat} {target : Multiset Tile}
    (h : LocalTarget hand occupied canStart tiles position 0 0 melds heads missing target)
    (distinct : tiles.Nodup) (hHeads : heads ≤ 1)
    (geometry : ∀ offset tile rest, tiles.drop offset = tile :: rest →
      canStart (position + offset) tile = true →
      ∃ seq : Shuntsu, ∃ suffix, tile :: rest = seq.orderedTiles ++ suffix) :
    ∃ pair : Option Pair, ∃ candidates : List MentsuCandidate,
      candidates.length = melds ∧ (pair.isSome = true ↔ heads = 1) ∧
      pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates = target ∧
      (∀ tile, tile ∉ tiles → target.count tile = 0) ∧
      (∀ tile ∈ tiles, target.count tile + occupied.count tile ≤ copiesPerTile) ∧
      countDeficit hand.counts (TileCounts.ofMultiset target) = missing := by
  have hz : carryTiles tiles 0 0 = 0 := by
    cases tiles with
    | nil => rfl
    | cons tile rest => cases rest <;> simp [carryTiles]
  obtain ⟨pair, candidates, hLength, hPair, hTiles⟩ := h.coreWithCarry hHeads geometry
  rw [hz, Multiset.add_zero] at hTiles
  obtain ⟨hSupport, hCapacity, _, hDeficit⟩ := h.materialize distinct
  exact ⟨pair, candidates, hLength, hPair, hTiles, hSupport, hCapacity, hDeficit⟩

def regionTiles (suit : Option Suit) : List Tile :=
  suit.elim (List.ofFn Tile.honor) (fun s => List.ofFn fun rank : Rank => Tile.suited s rank)

theorem regionTiles_drop_shuntsu (seq : Shuntsu) :
    let tiles := regionTiles (some seq.suit)
    tiles.drop seq.start.val = seq.orderedTiles ++ tiles.drop (seq.start.val + 3) := by
  rcases seq with ⟨suit, start⟩
  intro tiles
  have hn : tiles.length = 9 := by simp [tiles, regionTiles]
  have h0 : start.val < tiles.length := by omega
  have h1 : start.val + 1 < tiles.length := by omega
  have h2 : start.val + 2 < tiles.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2]
  simp only [tiles, regionTiles, Option.elim, List.getElem_ofFn, Shuntsu.orderedTiles, ShuntsuStart.firstRank,
    ShuntsuStart.middleRank, ShuntsuStart.lastRank, List.cons_append, List.nil_append]

theorem regionTiles_nodup (suit : Option Suit) : (regionTiles suit).Nodup := by
  cases suit with
  | none => exact List.nodup_ofFn_ofInjective fun _ _ h => Tile.honor.inj h
  | some s => exact List.nodup_ofFn_ofInjective fun _ _ h => (Tile.suited.inj h).2

/-- Forward Core correspondence for the same regional scans used by `minimumSearch`. -/
theorem LocalTarget.toCoreOfRegion {hand : Hand} {occupied : Multiset Tile}
    (suit : Option Suit) {melds heads missing : Nat} {target : Multiset Tile}
    (hHeads : heads ≤ 1)
    (h : let tiles := regionTiles suit
         LocalTarget hand occupied (fun pos _ => suit.isSome && pos + 2 < tiles.length)
           tiles 0 0 0 melds heads missing target) :
    let tiles := regionTiles suit
    ∃ pair : Option Pair, ∃ candidates : List MentsuCandidate,
      candidates.length = melds ∧ (pair.isSome = true ↔ heads = 1) ∧
      pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates = target ∧
      (∀ tile, tile ∉ tiles → target.count tile = 0) ∧
      (∀ tile ∈ tiles, target.count tile + occupied.count tile ≤ copiesPerTile) ∧
      countDeficit hand.counts (TileCounts.ofMultiset target) = missing := by
  cases suit with
  | none =>
    apply h.toCoreDecomposition (regionTiles_nodup none) hHeads
    simp
  | some suit =>
    apply h.toCoreDecomposition (regionTiles_nodup (some suit)) hHeads
    intro offset tile rest hd hs
    have hStart : offset < 7 := by
      have hBound : offset + 2 < 9 := by simpa [regionTiles] using hs
      omega
    exact ⟨⟨suit, ⟨offset, hStart⟩⟩, _,
      hd.symm.trans (regionTiles_drop_shuntsu ⟨suit, ⟨offset, hStart⟩⟩)⟩

end Shanten.Experimental.SuitDP
