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

theorem LocalTarget.nil_indices {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {position previous older melds heads missing : Nat}
    (h : LocalTarget hand occupied canStart [] position previous older melds heads missing) :
    previous = 0 ∧ older = 0 ∧ melds = 0 ∧ heads = 0 ∧ missing = 0 := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem LocalTarget.singleton_previous_eq_zero {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tile : Tile}
    {position previous older melds heads missing : Nat}
    (h : LocalTarget hand occupied canStart [tile] position previous older melds heads missing) :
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
    (h : LocalTarget hand occupied canStart [tile] position previous older melds heads missing) :
    carryTiles [tile] previous older = Multiset.replicate older tile := by
  have hPrevious := LocalTarget.singleton_previous_eq_zero h
  simp [carryTiles, hPrevious]

theorem carryTiles_card_of_localTarget {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tiles : List Tile}
    {position previous older melds heads missing : Nat}
    (h : LocalTarget hand occupied canStart tiles position previous older melds heads missing) :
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

/-- If sequences are forbidden, every target is represented by triplets and at most
    one pair from the shared Core domain model. -/
theorem LocalTarget.toCoreDecomposition {hand : Hand} {occupied : Multiset Tile}
    {canStart : Nat → Tile → Bool} {tiles : List Tile}
    {position previous older melds heads missing : Nat}
    (h : LocalTarget hand occupied canStart tiles position previous older melds heads missing)
    (hPrevious : previous = 0) (hOlder : older = 0)
    (hHeads : heads ≤ 1) (hNoSequences : ∀ pos tile, canStart pos tile = false) :
    ∃ target : Multiset Tile, ∃ pair : Option Pair, ∃ candidates : List MentsuCandidate,
      candidates.length = melds ∧
      pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates = target ∧
      target.card = 3 * melds + 2 * heads ∧
      (pair.isSome = true ↔ heads = 1) := by
  induction tiles generalizing position previous older melds heads missing with
  | nil =>
      cases h
      refine ⟨0, none, [], by rfl, ?_, by simp, ?_⟩
      · simp [MentsuCandidateList.tiles]
      · simp
  | cons tile rest ih =>
    cases h with
    | @cons _ _ position previous older melds heads missing starts triplet head
        hStart hTriplet hCapacity tail =>
      have hStarts : starts = 0 := by
        apply hStart
        exact hNoSequences position tile
      subst starts
      have hPrevious : previous = 0 := by omega
      have hOlder : older = 0 := by omega
      subst previous
      subst older
      have hHead : head = 0 ∨ head = 1 := by omega
      rcases hHead with rfl | rfl
      · obtain ⟨restTarget, pair, restCandidates, hLength, hTiles, hCard, hPair⟩ :=
          ih tail rfl rfl (by omega)
        refine ⟨Multiset.replicate (3 * triplet) tile + restTarget, pair,
          List.replicate triplet (.koutsu tile) ++ restCandidates, ?_, ?_, ?_, ?_⟩
        · simp [hLength]
        · rw [candidateTiles_append, tripletCandidates_tiles tile triplet hTriplet]
          calc
            pair.elim 0 Pair.tiles +
                (Multiset.replicate (3 * triplet) tile +
                  MentsuCandidateList.tiles restCandidates) =
                (pair.elim 0 Pair.tiles +
                  MentsuCandidateList.tiles restCandidates) +
                  Multiset.replicate (3 * triplet) tile := by ac_rfl
            _ = restTarget + Multiset.replicate (3 * triplet) tile := by rw [hTiles]
            _ = Multiset.replicate (3 * triplet) tile + restTarget := by ac_rfl
        · simp only [Multiset.card_add, Multiset.card_replicate, hCard]
          omega
        · simpa using hPair
      · have hTailHeads : heads = 0 := by omega
        obtain ⟨restTarget, restPair, restCandidates, hLength, hTiles, hCard, hPair⟩ :=
          ih tail rfl rfl (by omega)
        have hRestNone : restPair = none := by
          cases restPair with
          | none => rfl
          | some pair => simp [hTailHeads] at hPair
        have hTiles' : MentsuCandidateList.tiles restCandidates = restTarget := by
          simpa [hRestNone] using hTiles
        refine ⟨Multiset.replicate (3 * triplet + 2) tile + restTarget, some ⟨tile⟩,
          List.replicate triplet (.koutsu tile) ++ restCandidates, ?_, ?_, ?_,
          by simp [hTailHeads]⟩
        · simp [hLength]
        · change Pair.tiles ⟨tile⟩ +
            MentsuCandidateList.tiles
              (List.replicate triplet (.koutsu tile) ++ restCandidates) = _
          rw [Pair.tiles_eq_replicate, candidateTiles_append,
            tripletCandidates_tiles tile triplet hTriplet, hTiles']
          rw [← Multiset.add_assoc, ← Multiset.replicate_add 2 (3 * triplet) tile,
            Nat.add_comm 2 (3 * triplet)]
        · simp only [Multiset.card_add, Multiset.card_replicate, hCard]
          omega

end Shanten.Experimental.SuitDP
