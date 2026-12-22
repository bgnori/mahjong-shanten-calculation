module

public import Shanten.Experimental.SuitDP.Reverse
public import Shanten.Capacity.HandSnapshot
public import Shanten.Capacity.Overall
public import Shanten.SnapshotSearch

@[expose] public section

namespace Shanten.Experimental.SuitDP

open MahjongDomain

private def tileRegion : Tile → Option Suit
  | .suited s _ => some s
  | .honor _ => none

private def candidateRegion : MentsuCandidate → Option Suit
  | .shuntsu seq => some seq.suit
  | .koutsu tile => tileRegion tile

private theorem mem_regionTiles (tile : Tile) (region : Option Suit) :
    tile ∈ regionTiles region ↔ tileRegion tile = region := by
  cases tile <;> cases region <;>
    simp only [regionTiles, tileRegion, Option.elim, List.mem_ofFn] <;> simp
  exact eq_comm

private theorem candidate_region (c : MentsuCandidate) :
    (∃ tile, tile ∈ c.tiles) ∧ (∀ tile ∈ c.tiles, tileRegion tile = candidateRegion c) := by
  cases c with
  | koutsu tile =>
    simp [MentsuCandidate.tiles, MentsuCandidate.orderedTiles, candidateRegion]
  | shuntsu seq =>
    refine ⟨⟨Tile.suited seq.suit (ShuntsuStart.firstRank seq.start), by
      simp [MentsuCandidate.tiles, MentsuCandidate.orderedTiles,
      Shuntsu.orderedTiles]⟩, ?_⟩
    intro t ht
    simp [MentsuCandidate.tiles, MentsuCandidate.orderedTiles, Shuntsu.orderedTiles] at ht
    rcases ht with rfl | rfl | rfl <;> rfl

private theorem candidates_supported (cs : List MentsuCandidate) (scope : Option Suit → Prop) :
    (∀ tile ∈ MentsuCandidateList.tiles cs, scope (tileRegion tile)) ↔
      (∀ c ∈ cs, scope (candidateRegion c)) := by
  induction cs with
  | nil => simp [MentsuCandidateList.tiles]
  | cons c cs ih =>
    have hc : (∀ tile ∈ c.tiles, scope (tileRegion tile)) ↔ scope (candidateRegion c) := by
      obtain ⟨⟨t, ht⟩, h⟩ := candidate_region c
      exact ⟨fun hs => h t ht ▸ hs t ht, fun hs t ht => (h t ht).symm ▸ hs⟩
    simp [MentsuCandidateList.tiles, Multiset.mem_add, or_imp, forall_and, hc, ih]

private structure Parts where
  pair : Option Pair
  candidates : List MentsuCandidate

private def Parts.tiles (p : Parts) : Multiset Tile :=
  p.pair.elim 0 Pair.tiles + MentsuCandidateList.tiles p.candidates

private def Parts.heads (p : Parts) : Nat :=
  if p.pair.isSome then 1 else 0

private def Parts.supported (p : Parts) (scope : Option Suit → Prop) : Prop :=
  (∀ q ∈ p.pair, scope (tileRegion q.tile)) ∧
    (∀ c ∈ p.candidates, scope (candidateRegion c))

private theorem Parts.supported_iff (p : Parts) (scope : Option Suit → Prop) :
    p.supported scope ↔ ∀ tile ∈ p.tiles, scope (tileRegion tile) := by
  rcases p with ⟨pair, cs⟩
  cases pair <;>
    simp [Parts.supported, Parts.tiles, Pair.tiles_eq_replicate, or_imp,
      forall_and, candidates_supported]

private def ScopedCosts (hand : Hand) (occupied : Multiset Tile)
    (scope : Option Suit → Prop) (melds heads cost : Nat) : Prop :=
  ∃ p : Parts, p.candidates.length = melds ∧ p.heads = heads ∧ p.supported scope ∧
    (∀ tile, scope (tileRegion tile) → p.tiles.count tile + occupied.count tile ≤ copiesPerTile) ∧
    countDeficit hand.counts (TileCounts.ofMultiset p.tiles) = cost

private theorem scoped_singleton (hand : Hand) (occupied : Multiset Tile)
    (suit : Option Suit) (m p c : Nat) (hp : p ≤ 1) :
    ScopedCosts hand occupied (· = suit) m p c ↔ CoreRegionCosts hand occupied suit m p c := by
  have hHeads (pair : Option Pair) : (Parts.mk pair []).heads = p ↔
      (pair.isSome = true ↔ p = 1) := by
    cases pair <;> simp [Parts.heads] <;> omega
  constructor
  · rintro ⟨⟨pair, cs⟩, hm, hh, hs, cap, cost⟩
    exact ⟨pair, cs, hm, (hHeads pair).mp hh, fun tile ht =>
      (mem_regionTiles tile suit).mpr ((Parts.supported_iff _ _).mp hs tile ht),
      fun tile ht => cap tile ((mem_regionTiles tile suit).mp ht), cost⟩
  · rintro ⟨pair, cs, hm, hh, hs, cap, cost⟩
    exact ⟨⟨pair, cs⟩, hm, (hHeads pair).mpr hh, (Parts.supported_iff _ _).mpr
      (fun tile ht => (mem_regionTiles tile suit).mp (hs tile ht)),
      fun tile ht => cap tile ((mem_regionTiles tile suit).mpr ht), cost⟩

private theorem Parts.zero_outside {p : Parts} {scope : Option Suit → Prop}
    (hs : p.supported scope) {tile : Tile} (hout : ¬ scope (tileRegion tile)) :
    p.tiles.count tile = 0 :=
  Multiset.count_eq_zero.mpr (fun ht => hout ((p.supported_iff scope).mp hs tile ht))

private theorem disjoint_deficit (hand : Hand) (a b : Multiset Tile)
    (disjoint : ∀ tile, a.count tile = 0 ∨ b.count tile = 0) :
    countDeficit hand.counts (TileCounts.ofMultiset (a + b)) =
      countDeficit hand.counts (TileCounts.ofMultiset a) +
      countDeficit hand.counts (TileCounts.ofMultiset b) := by
  simp only [countDeficit, TileCounts.ofMultiset, Multiset.count_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro tile _
  rcases disjoint tile with h | h <;> simp [h]

private theorem candidates_partition (cs : List MentsuCandidate) (f : MentsuCandidate → Bool) :
    (cs.filter f).length + (cs.filter (fun c => !f c)).length = cs.length ∧
    MentsuCandidateList.tiles (cs.filter f) +
      MentsuCandidateList.tiles (cs.filter (fun c => !f c)) = MentsuCandidateList.tiles cs := by
  induction cs with
  | nil => simp [MentsuCandidateList.tiles]
  | cons c cs ih =>
    cases h : f c <;> simp [h, MentsuCandidateList.tiles] <;>
      constructor
    all_goals (first | omega | (rw [← ih.2]; ac_rfl))

private theorem disjoint_parts {a b : Parts} {left right : Option Suit → Prop}
    (ha : a.supported left) (hb : b.supported right)
    (hDisjoint : ∀ r, left r → ¬ right r) :
    ∀ tile, a.tiles.count tile = 0 ∨ b.tiles.count tile = 0 := by
  intro tile
  by_cases h : left (tileRegion tile)
  · exact Or.inr (b.zero_outside hb (hDisjoint _ h))
  · exact Or.inl (a.zero_outside ha h)

private theorem scoped_combine (hand : Hand) (occupied : Multiset Tile)
    (left right : Option Suit → Prop) (disjoint : ∀ r, left r → ¬ right r)
    (melds heads cost : Nat) (hHeads : heads ≤ 1) :
    CombinedCosts (ScopedCosts hand occupied left) (ScopedCosts hand occupied right)
      melds heads cost ↔ ScopedCosts hand occupied (fun r => left r ∨ right r) melds heads cost := by
  classical
  constructor
  · rintro ⟨lm, lp, rm, rp, lc, rc, hm, hp,
      ⟨a, haM, haP, haS, haC, haD⟩, ⟨b, hbM, hbP, hbS, hbC, hbD⟩, hCost⟩
    let p : Parts := ⟨a.pair.or b.pair, a.candidates ++ b.candidates⟩
    have hPair (q : Pair) (hq : q ∈ p.pair) : q ∈ a.pair ∨ q ∈ b.pair := by
      cases ha : a.pair <;> simp_all [p]
    have hHead : p.heads = heads := by
      cases ha : a.pair <;> cases hb : b.pair <;>
        simp [p, Parts.heads, ha, hb] at haP hbP ⊢ <;> omega
    have hTiles : a.tiles + b.tiles = p.tiles := by
      simp only [p, Parts.tiles, candidateTiles_append]
      have hPairTiles : (a.pair.or b.pair).elim 0 Pair.tiles =
          a.pair.elim 0 Pair.tiles + b.pair.elim 0 Pair.tiles := by
        cases ha : a.pair <;> cases hb : b.pair <;>
          simp [Parts.heads, ha, hb] at haP hbP ⊢
        omega
      rw [hPairTiles]
      ac_rfl
    refine ⟨p, by simpa [p, haM, hbM] using hm, hHead, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro q hq
      rcases hPair q hq with h | h
      · exact Or.inl (haS.1 q h)
      · exact Or.inr (hbS.1 q h)
    · intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact Or.inl (haS.2 c h)
      · exact Or.inr (hbS.2 c h)
    · intro tile hs
      rw [← hTiles, Multiset.count_add]
      rcases hs with hs | hs
      · rw [b.zero_outside hbS (disjoint _ hs), Nat.add_zero]
        exact haC tile hs
      · rw [a.zero_outside haS (fun h => disjoint _ h hs), Nat.zero_add]
        exact hbC tile hs
    · rw [← hTiles, disjoint_deficit hand _ _ (disjoint_parts haS hbS disjoint), haD, hbD, hCost]
  · rintro ⟨p, hm, hp, hs, cap, hCost⟩
    let choosePair := fun q : Pair => decide (right (tileRegion q.tile))
    let chooseCandidate := fun c : MentsuCandidate => decide (right (candidateRegion c))
    let a : Parts := ⟨p.pair.filter (fun q => !choosePair q),
      p.candidates.filter (fun c => !chooseCandidate c)⟩
    let b : Parts := ⟨p.pair.filter choosePair, p.candidates.filter chooseCandidate⟩
    have haS : a.supported left := by
      constructor
      · intro q hq
        obtain ⟨hmem, hnot⟩ := Option.mem_filter_iff.mp hq
        exact (hs.1 q hmem).resolve_right (by simpa [choosePair] using hnot)
      · intro c hc
        obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hc
        exact (hs.2 c hmem).resolve_right (by simpa [chooseCandidate] using hnot)
    have hbS : b.supported right := by
      constructor
      · intro q hq
        simpa [choosePair] using (Option.mem_filter_iff.mp hq).2
      · intro c hc
        simpa [chooseCandidate] using (List.mem_filter.mp hc).2
    have hCandidates := candidates_partition p.candidates chooseCandidate
    have hPair :
        a.heads + b.heads = p.heads ∧
        a.pair.elim 0 Pair.tiles + b.pair.elim 0 Pair.tiles = p.pair.elim 0 Pair.tiles := by
      cases he : p.pair with
      | none => simp [a, b, Parts.heads, he]
      | some q => cases hq : choosePair q <;>
          simp [a, b, Parts.heads, he, Option.filter_some, hq]
    have hTiles : a.tiles + b.tiles = p.tiles := by
      unfold Parts.tiles
      calc
        _ = (a.pair.elim 0 Pair.tiles + b.pair.elim 0 Pair.tiles) +
            (MentsuCandidateList.tiles b.candidates + MentsuCandidateList.tiles a.candidates) := by ac_rfl
        _ = _ := by rw [hPair.2, hCandidates.2]
    refine ⟨a.candidates.length, a.heads, b.candidates.length, b.heads,
      countDeficit hand.counts (TileCounts.ofMultiset a.tiles),
      countDeficit hand.counts (TileCounts.ofMultiset b.tiles),
      ?_, hPair.1.trans hp, ⟨a, rfl, rfl, haS, ?_, rfl⟩, ⟨b, rfl, rfl, hbS, ?_, rfl⟩, ?_⟩
    · exact (Nat.add_comm ..).trans (hCandidates.1.trans hm)
    · intro tile ht
      have hc := cap tile (Or.inl ht)
      rw [← hTiles, Multiset.count_add] at hc
      omega
    · intro tile ht
      have hc := cap tile (Or.inr ht)
      rw [← hTiles, Multiset.count_add] at hc
      omega
    · rw [← disjoint_deficit hand _ _ (disjoint_parts haS hbS disjoint), hTiles, hCost]

private theorem coreRegionsCosts_iff_scoped (hand : Hand) (occupied : Multiset Tile)
    (regions : List (Option Suit)) (distinct : regions.Nodup)
    (m p c : Nat) (hHeads : p ≤ 1) :
    CoreRegionsCosts hand occupied regions m p c ↔
      ScopedCosts hand occupied (· ∈ regions) m p c := by
  induction regions using List.reverseRecOn generalizing m p c with
  | nil =>
    change (m = 0 ∧ p = 0 ∧ c = 0) ↔ _
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨⟨none, []⟩, rfl, rfl, by simp [Parts.supported], by simp,
        by simp [Parts.tiles, MentsuCandidateList.tiles, countDeficit, TileCounts.ofMultiset]⟩
    · rintro ⟨⟨pair, cs⟩, hm, hp, hs, _, hCost⟩
      have hPair : pair = none := by
        cases pair with
        | none => rfl
        | some q => simpa [Parts.supported] using hs.1 q (by simp)
      have hCs : cs = [] := by
        cases cs with
        | nil => rfl
        | cons x xs => simpa [Parts.supported] using hs.2 x (by simp)
      subst pair cs
      exact ⟨hm.symm, hp.symm, by simpa [Parts.tiles, MentsuCandidateList.tiles,
        countDeficit, TileCounts.ofMultiset] using hCost.symm⟩
  | append_singleton regions suit ih =>
    have hn := List.nodup_append'.mp distinct
    have hDisjoint : ∀ r, r ∈ regions → ¬ r = suit := fun r hr he =>
      hn.2.2 hr (by simp [he])
    have hMerge := scoped_combine hand occupied (· ∈ regions) (· = suit) hDisjoint m p c hHeads
    have hScope : (fun r => r ∈ regions ∨ r = suit) = (fun r => r ∈ regions ++ [suit]) := by
      funext r
      simp
    rw [hScope] at hMerge
    rw [← hMerge]
    unfold CoreRegionsCosts
    rw [List.foldl_append]
    change CombinedCosts (CoreRegionsCosts hand occupied regions) (CoreRegionCosts hand occupied suit)
      m p c ↔ _
    constructor
    · rintro ⟨lm, lp, rm, rp, lc, rc, hm, hp, hl, hr, hc⟩
      exact ⟨lm, lp, rm, rp, lc, rc, hm, hp,
        (ih hn.1 lm lp lc (by omega)).mp hl,
        (scoped_singleton hand occupied suit rm rp rc (by omega)).mpr hr, hc⟩
    · rintro ⟨lm, lp, rm, rp, lc, rc, hm, hp, hl, hr, hc⟩
      exact ⟨lm, lp, rm, rp, lc, rc, hm, hp,
        (ih hn.1 lm lp lc (by omega)).mpr hl,
        (scoped_singleton hand occupied suit rm rp rc (by omega)).mp hr, hc⟩

/-- Costs of whole-hand Core completions that fit alongside the fixed tiles. -/
def CoreCompletionCosts (hand : Hand) (occupied : Multiset Tile)
    (melds cost : Nat) : Prop :=
  ∃ d : MentsuHandDecomposition,
    d.mentsuCandidates.length = melds ∧
    (∀ tile, d.tiles.count tile + occupied.count tile ≤ copiesPerTile) ∧
    countDeficit hand.counts d.counts = cost

/-- Splitting by suit preserves exactly the attainable whole-hand completion costs. -/
theorem coreRegionsCosts_iff_coreCompletionCosts (hand : Hand) (occupied : Multiset Tile)
    (melds cost : Nat) :
    CoreRegionsCosts hand occupied (Suit.all.map some ++ [none]) melds 1 cost ↔
      CoreCompletionCosts hand occupied melds cost := by
  have distinct : (Suit.all.map some ++ [none]).Nodup := by decide
  have covered (r : Option Suit) : r ∈ Suit.all.map some ++ [none] := by
    cases r with
    | none => decide
    | some s => cases s <;> decide
  rw [coreRegionsCosts_iff_scoped hand occupied _ distinct _ _ _ (by decide)]
  constructor
  · rintro ⟨⟨pair, cs⟩, hm, hp, _, cap, cost⟩
    cases pair with
    | none => simp [Parts.heads] at hp
    | some pair => exact ⟨⟨pair, cs⟩, hm, fun tile => cap tile (covered _), cost⟩
  · rintro ⟨⟨pair, cs⟩, hm, cap, cost⟩
    exact ⟨⟨some pair, cs⟩, hm, rfl, ⟨fun _ _ => covered _, fun _ _ => covered _⟩,
      fun tile _ => cap tile, cost⟩

theorem minimumSearch_core_completion (fixed : List Shanten.Capacity.FixedMeld) (hand : Hand) :
    ∃ result : Option Nat,
      IsMinimumCost (CoreCompletionCosts hand (Shanten.Capacity.fixedTiles fixed)
        (4 - hand.fixedMelds)) result ∧
      minimumSearch fixed hand = result.map (fun missing => (missing : Int) - 1) := by
  obtain ⟨result, h, hv⟩ := minimumSearch_core_regions fixed hand
  have hCosts :
      CoreRegionsCosts hand (Shanten.Capacity.fixedTiles fixed)
        (Suit.all.map some ++ [none]) (4 - hand.fixedMelds) 1 =
      CoreCompletionCosts hand (Shanten.Capacity.fixedTiles fixed) (4 - hand.fixedMelds) :=
    funext (fun cost => propext (coreRegionsCosts_iff_coreCompletionCosts hand _ _ cost))
  rw [hCosts] at h
  exact ⟨result, h, hv⟩

private theorem mem_distances_iff_coreCompletionCosts
    {fixed : List Shanten.Capacity.FixedMeld} {hand : Hand}
    (valid : Shanten.Capacity.ValidHand fixed hand) (cost : Nat) :
    cost ∈ Shanten.Capacity.generalMentsuHandDistances fixed hand ↔
      CoreCompletionCosts hand (Shanten.Capacity.fixedTiles fixed) (4 - hand.fixedMelds) cost := by
  have hFixed : hand.fixedMelds ≤ 4 := valid.1 ▸ valid.2.1
  rw [Shanten.Capacity.generalMentsuHandDistances, Finset.mem_image]
  constructor
  · rintro ⟨state, hState, hCost⟩
    obtain ⟨pair, cs, hLength, hCap, rfl⟩ :=
      (Shanten.Capacity.mem_generalMentsuHandStates_iff valid state).mp hState
    have hm : cs.length = 4 - hand.fixedMelds := by omega
    exact ⟨⟨⟨pair⟩, cs⟩, hm, hCap.2.2, hCost⟩
  · rintro ⟨⟨pair, cs⟩, hLength, hCap, hCost⟩
    change cs.length = 4 - hand.fixedMelds at hLength
    refine ⟨generalMentsuHandStateFor hand (mentsuHandTarget pair.tile cs), ?_, hCost⟩
    exact (Shanten.Capacity.mem_generalMentsuHandStates_iff valid _).mpr
      ⟨pair.tile, cs, by omega, ⟨valid.1, valid.2.1, hCap⟩, rfl⟩

private theorem minimum_unique {costs : Nat → Prop} {a b : Option Nat}
    (ha : IsMinimumCost costs a) (hb : IsMinimumCost costs b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (ha b hb.1).elim
  | some a =>
    cases b with
    | none => exact (hb a ha.1).elim
    | some b => exact congrArg some (Nat.le_antisymm (ha.2 b hb.1) (hb.2 a ha.1))

/-- On a valid fixed context, uncached SuitDP agrees with the reference capacity search,
    including when no completion fits. -/
theorem minimumSearch_eq_capacity_search
    {fixed : List Shanten.Capacity.FixedMeld} {hand : Hand}
    (valid : Shanten.Capacity.ValidHand fixed hand) :
    minimumSearch fixed hand = Shanten.Capacity.generalMentsuHandMinimumSearch fixed hand := by
  obtain ⟨result, hMin, hValue⟩ := minimumSearch_core_completion fixed hand
  rw [hValue]
  let distances := Shanten.Capacity.generalMentsuHandDistances fixed hand
  change result.map (fun missing => (missing : Int) - 1) =
    if h : distances.Nonempty then some ((distances.min' h : Int) - 1) else none
  split
  · rename_i h
    let hBest := distances.min' h
    have hReference : IsMinimumCost (CoreCompletionCosts hand (Shanten.Capacity.fixedTiles fixed)
        (4 - hand.fixedMelds)) (some hBest) :=
      ⟨(mem_distances_iff_coreCompletionCosts valid hBest).mp (Finset.min'_mem ..),
        fun cost hc => Finset.min'_le distances cost
          ((mem_distances_iff_coreCompletionCosts valid cost).mpr hc)⟩
    rw [minimum_unique hMin hReference]
    rfl
  · rename_i h
    have hReference : IsMinimumCost (CoreCompletionCosts hand (Shanten.Capacity.fixedTiles fixed)
        (4 - hand.fixedMelds)) none :=
      fun cost hc => h ⟨cost, (mem_distances_iff_coreCompletionCosts valid cost).mpr hc⟩
    rw [minimum_unique hMin hReference]
    rfl

end Shanten.Experimental.SuitDP

namespace Shanten.Experimental.CachedSuitDP

/-- Correctness for an empty cache and for caches returned by earlier searches. -/
theorem minimumSearch_eq_capacity_search {cache : Cache}
    {fixed : List Shanten.Capacity.FixedMeld} {hand : Hand}
    (sound : cache.Sound) (valid : Shanten.Capacity.ValidHand fixed hand) :
    (minimumSearch cache fixed hand).1.Sound ∧
    (minimumSearch cache fixed hand).2 =
      Shanten.Capacity.generalMentsuHandMinimumSearch fixed hand := by
  obtain ⟨hSound, hValue⟩ := minimumSearch_sound cache fixed hand sound
  exact ⟨hSound, hValue.trans (SuitDP.minimumSearch_eq_capacity_search valid)⟩

end Shanten.Experimental.CachedSuitDP

namespace Shanten.SnapshotSearch

def Values.forShape (values : Values) : Shape → Option Int
  | .mentsuHand => values.mentsu
  | .sevenPairs => values.sevenPairs
  | .thirteenOrphans => values.thirteenOrphans

/-- The three results satisfy the mathematical specification, independently of
    the implementation that produced them. -/
def Values.SatisfiesSpec (values : Values) (fixed : List Capacity.FixedMeld)
    (hand : Hand) : Prop :=
  ∀ shape, match values.forShape shape with
    | some value => Capacity.IsShapeShanten fixed hand shape value
    | none => ¬ Applicable shape hand

theorem Values.eq_of_satisfiesSpec {left right : Values}
    (hleft : left.SatisfiesSpec fixed hand) (hright : right.SatisfiesSpec fixed hand) :
    left = right := by
  have same (shape : Shape) : left.forShape shape = right.forShape shape := by
    have hl := hleft shape
    have hr := hright shape
    cases ha : left.forShape shape <;> cases hb : right.forShape shape <;>
      simp only [ha] at hl <;> simp only [hb] at hr
    · rfl
    · exact (hl hr.1).elim
    · exact (hr hl.1).elim
    · exact congrArg some (Capacity.isShapeShanten_unique hl hr)
  cases left
  cases right
  exact Values.mk.injEq .. |>.mpr ⟨same .mentsuHand, same .sevenPairs, same .thirteenOrphans⟩

/-- The in-process snapshot entry preserves the cache invariant and all three
    reference results, including inapplicable shapes. -/
theorem evaluate_eq_shapeSearch {cache : Cache} {fixed : List Capacity.FixedMeld} {hand : Hand}
    (sound : cache.Sound) (valid : Capacity.ValidHand fixed hand) :
    let result := evaluate cache fixed hand
    result.1.Sound ∧
    result.2.mentsu = Capacity.shapeSearch fixed hand .mentsuHand ∧
    result.2.sevenPairs = Capacity.shapeSearch fixed hand .sevenPairs ∧
    result.2.thirteenOrphans = Capacity.shapeSearch fixed hand .thirteenOrphans := by
  obtain ⟨hSound, hValue⟩ := Experimental.CachedSuitDP.minimumSearch_eq_capacity_search sound valid
  exact ⟨hSound, hValue, rfl, rfl⟩

theorem evaluate_satisfiesSpec {cache : Cache} {fixed : List Capacity.FixedMeld}
    {hand : Hand} (sound : cache.Sound)
    (size : Capacity.IsThirteenTileEquivalentHand fixed hand ∨
      Capacity.IsFourteenTileEquivalentHand fixed hand) :
    (evaluate cache fixed hand).1.Sound ∧ (evaluate cache fixed hand).2.SatisfiesSpec fixed hand := by
  have valid : Capacity.ValidHand fixed hand := size.elim (·.1) (·.1)
  have hsize : tileCount hand + 3 * fixed.length = 13 ∨
      tileCount hand + 3 * fixed.length = 14 :=
    size.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  obtain ⟨hcache, hm, hs, ht⟩ := evaluate_eq_shapeSearch sound valid
  refine ⟨hcache, ?_⟩
  intro shape
  have hvalue : (evaluate cache fixed hand).2.forShape shape =
      Capacity.shapeSearch fixed hand shape := by
    cases shape
    · exact hm
    · exact hs
    · exact ht
  rw [hvalue]
  cases h : Capacity.shapeSearch fixed hand shape with
  | none => exact (Capacity.shapeSearch_eq_none_iff valid hsize shape).mp h
  | some value => exact (Capacity.shapeSearch_eq_some_iff valid hsize shape).mp h

/-- On a valid 13- or 14-tile-equivalent snapshot, the DB's in-process
    evaluation preserves cache soundness and returns the specified values. -/
theorem evaluate_snapshot_satisfiesSpec {cache : Cache} (sound : cache.Sound)
    (snapshot : MahjongDomain.HandSnapshot) :
    let projected := Capacity.ofHandSnapshot snapshot
    (Capacity.IsThirteenTileEquivalentHand projected.1 projected.2 ∨
      Capacity.IsFourteenTileEquivalentHand projected.1 projected.2) →
    let result := evaluate cache projected.1 projected.2
    result.1.Sound ∧ result.2.SatisfiesSpec projected.1 projected.2 :=
  fun size => evaluate_satisfiesSpec sound size

end Shanten.SnapshotSearch
