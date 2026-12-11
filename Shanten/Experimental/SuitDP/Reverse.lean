module

public import Shanten.Experimental.SuitDP.LocalTarget

@[expose] public section

namespace Shanten.Experimental.SuitDP

open MahjongDomain

/-- Placements can be superposed before checking physical capacity and pricing their deficit. -/
private inductive Placement (sequences : Bool) :
    List Tile → Nat → Nat → Nat → Nat → Multiset Tile → Prop
  | nil : Placement sequences [] 0 0 0 0 0
  | cons {tile rest previous older melds heads starts triplet head target}
      (allowed : starts ≠ 0 → sequences = true ∧ 2 ≤ rest.length)
      (tail : Placement sequences rest starts previous melds heads target) :
      Placement sequences (tile :: rest) previous older (starts + triplet + melds) (head + heads)
        (Multiset.replicate (starts + previous + older + 3 * triplet + 2 * head) tile + target)

private theorem Placement.empty (sequences : Bool) (tiles : List Tile) :
    Placement sequences tiles 0 0 0 0 0 := by
  induction tiles with
  | nil => exact .nil
  | cons tile rest ih =>
    simpa using (Placement.cons (tile := tile) (triplet := 0) (head := 0)
      (older := 0) (by simp) ih)

private theorem Placement.skip {sequences : Bool} {tiles : List Tile}
    {melds heads : Nat} {target : Multiset Tile}
    (h : Placement sequences tiles 0 0 melds heads target) (pre : List Tile) :
    Placement sequences (pre ++ tiles) 0 0 melds heads target := by
  induction pre with
  | nil => exact h
  | cons tile rest ih =>
    simpa using (Placement.cons (tile := tile) (triplet := 0) (head := 0)
      (older := 0) (by simp) ih)

private theorem Placement.add {sequences : Bool} {tiles : List Tile}
    {p₁ o₁ m₁ h₁ p₂ o₂ m₂ h₂ : Nat} {t₁ t₂ : Multiset Tile}
    (a : Placement sequences tiles p₁ o₁ m₁ h₁ t₁)
    (b : Placement sequences tiles p₂ o₂ m₂ h₂ t₂) :
    Placement sequences tiles (p₁ + p₂) (o₁ + o₂) (m₁ + m₂) (h₁ + h₂) (t₁ + t₂) := by
  induction a generalizing p₂ o₂ m₂ h₂ t₂ with
  | nil => cases b; exact .nil
  | @cons tile rest p₁ o₁ m₁ h₁ s₁ k₁ q₁ t₁ allow₁ tail₁ ih =>
    cases b with
    | @cons _ _ p₂ o₂ m₂ h₂ s₂ k₂ q₂ t₂ allow₂ tail₂ =>
      have allow : s₁ + s₂ ≠ 0 → sequences = true ∧ 2 ≤ rest.length := by
        intro hs
        by_cases hz : s₁ = 0
        · exact allow₂ (by omega)
        · exact allow₁ hz
      have eM : s₁ + s₂ + (k₁ + k₂) + (m₁ + m₂) = s₁ + k₁ + m₁ + (s₂ + k₂ + m₂) := by
        omega
      have eH : q₁ + q₂ + (h₁ + h₂) = q₁ + h₁ + (q₂ + h₂) := by omega
      have eCount :
          s₁ + s₂ + (p₁ + p₂) + (o₁ + o₂) + 3 * (k₁ + k₂) + 2 * (q₁ + q₂) =
          (s₁ + p₁ + o₁ + 3 * k₁ + 2 * q₁) + (s₂ + p₂ + o₂ + 3 * k₂ + 2 * q₂) := by
        omega
      have joined := Placement.cons (tile := tile) (older := o₁ + o₂)
        (triplet := k₁ + k₂) (head := q₁ + q₂) allow (ih tail₂)
      rw [eM, eH, eCount, Multiset.replicate_add] at joined
      convert joined using 1; ac_rfl

private theorem Placement.single {sequences : Bool} {tiles : List Tile} {tile : Tile}
    (h : tile ∈ tiles) (triplet head : Nat) :
    Placement sequences tiles 0 0 triplet head (Multiset.replicate (3 * triplet + 2 * head) tile) := by
  obtain ⟨pre, suffix, rfl⟩ := List.mem_iff_append.mp h
  apply Placement.skip _ pre
  simpa using (Placement.cons (tile := tile) (triplet := triplet) (head := head)
    (older := 0) (by simp) (Placement.empty sequences suffix))

private theorem Placement.sequence (seq : Shuntsu) (pre suffix : List Tile) :
    Placement true (pre ++ seq.orderedTiles ++ suffix) 0 0 1 0 seq.tiles := by
  rcases seq with ⟨suit, start⟩
  let first := Tile.suited suit (ShuntsuStart.firstRank start)
  let middle := Tile.suited suit (ShuntsuStart.middleRank start)
  let last := Tile.suited suit (ShuntsuStart.lastRank start)
  change Placement true (pre ++ [first, middle, last] ++ suffix) 0 0 1 0 _
  rw [List.append_assoc]
  apply Placement.skip _ pre
  rw [shuntsuTiles_eq_rankTiles]
  have hLast := Placement.cons (tile := last) (triplet := 0) (head := 0)
    (older := 1) (by simp) (Placement.empty true suffix)
  have hMiddle := Placement.cons (tile := middle) (triplet := 0) (head := 0)
    (older := 0) (by simp) hLast
  have hFirst := Placement.cons (tile := first) (triplet := 0) (head := 0)
    (older := 0) (by simp) hMiddle
  change Placement true ([first, middle, last] ++ suffix) 0 0 1 0
    (Multiset.replicate 1 first + Multiset.replicate 1 middle + Multiset.replicate 1 last)
  rw [Multiset.add_assoc, ← Multiset.add_zero (Multiset.replicate 1 last)]
  exact hFirst

private theorem Placement.toLocalTarget {sequences : Bool} {tiles : List Tile}
    {previous older melds heads : Nat} {target : Multiset Tile}
    (h : Placement sequences tiles previous older melds heads target)
    (hand : Hand) (occupied : Multiset Tile) (position endPos : Nat)
    (hEnd : position + tiles.length = endPos)
    (capacity : ∀ tile ∈ tiles, target.count tile + occupied.count tile ≤ copiesPerTile) :
    ∃ missing, LocalTarget hand occupied (fun pos _ => sequences && pos + 2 < endPos)
      tiles position previous older melds heads missing target := by
  induction h generalizing position with
  | nil => exact ⟨0, .nil⟩
  | @cons tile rest previous older melds heads starts triplet head target allowed tail ih =>
    have hTile := capacity tile (by simp)
    simp only [Multiset.count_add, Multiset.count_replicate_self] at hTile
    obtain ⟨missing, hTail⟩ := ih (position + 1) (by simp at hEnd; omega) (by
      intro t ht
      have hc := capacity t (List.mem_cons_of_mem _ ht)
      simp only [Multiset.count_add] at hc
      omega)
    refine ⟨_, .cons ?_ ?_ (by omega) hTail⟩
    · intro hz
      by_contra hn
      obtain ⟨hSeq, hRest⟩ := allowed hn
      have hPos : position + 2 < endPos := by simp at hEnd; omega
      simp [hSeq, hPos] at hz
    · have hFour : copiesPerTile = 4 := rfl
      omega

private theorem Placement.ofCandidates {sequences : Bool} {tiles : List Tile}
    (candidates : List MentsuCandidate)
    (place : ∀ candidate ∈ candidates, Placement sequences tiles 0 0 1 0 candidate.tiles) :
    Placement sequences tiles 0 0 candidates.length 0 (MentsuCandidateList.tiles candidates) := by
  induction candidates with
  | nil => exact Placement.empty sequences tiles
  | cons first rest ih =>
    have p := (place first (by simp)).add (ih fun c hc =>
      place c (List.mem_cons_of_mem _ hc))
    simpa [MentsuCandidateList.tiles, Nat.add_comm 1 rest.length] using p

private theorem mem_candidateTiles {candidate : MentsuCandidate} {candidates : List MentsuCandidate}
    (h : candidate ∈ candidates) {tile : Tile} (ht : tile ∈ candidate.tiles) :
    tile ∈ MentsuCandidateList.tiles candidates := by
  induction candidates with
  | nil => simp at h
  | cons first rest ih =>
    rw [MentsuCandidateList.tiles, Multiset.mem_add]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Or.inl ht
    · exact Or.inr (ih hm)

private theorem regionCandidate (suit : Option Suit) (candidate : MentsuCandidate)
    (support : ∀ tile ∈ candidate.tiles, tile ∈ regionTiles suit) :
    Placement suit.isSome (regionTiles suit) 0 0 1 0 candidate.tiles := by
  cases candidate with
  | koutsu tile =>
    exact Placement.single (support tile (by
      simp [MentsuCandidate.tiles, MentsuCandidate.orderedTiles])) 1 0
  | shuntsu seq =>
    rcases seq with ⟨s, start⟩
    have hm := support (Tile.suited s (ShuntsuStart.firstRank start)) (by
      simp [MentsuCandidate.tiles, MentsuCandidate.orderedTiles, Shuntsu.orderedTiles])
    cases suit with
    | none =>
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      cases hi
    | some suit =>
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      have hs := (Tile.suited.inj hi).1
      subst suit
      let tiles := regionTiles (some s)
      have hSegment := regionTiles_drop_shuntsu ⟨s, start⟩
      have hPlaced := Placement.sequence ⟨s, start⟩ (tiles.take start.val) (tiles.drop (start.val + 3))
      rw [List.append_assoc, ← hSegment, List.take_append_drop] at hPlaced
      exact hPlaced

/-- A capacity-valid Core decomposition supported in one scan region yields the
    exact same positional target. Repeated candidates are counted with multiplicity. -/
theorem LocalTarget.ofCoreOfRegion (hand : Hand) (occupied : Multiset Tile)
    (suit : Option Suit) (pair : Option Pair) (candidates : List MentsuCandidate)
    (support : ∀ tile ∈ pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates,
      tile ∈ regionTiles suit)
    (capacity : ∀ tile ∈ regionTiles suit,
      (pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates).count tile +
          occupied.count tile ≤ copiesPerTile) :
    let tiles := regionTiles suit
    let target := pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates
    LocalTarget hand occupied (fun pos _ => suit.isSome && pos + 2 < tiles.length)
      tiles 0 0 0 candidates.length (if pair.isSome then 1 else 0)
      (countDeficit hand.counts (TileCounts.ofMultiset target)) target := by
  dsimp only
  let tiles := regionTiles suit
  have hp : Placement suit.isSome tiles 0 0 0 (if pair.isSome then 1 else 0) (pair.elim 0 Pair.tiles) := by
    cases pair with
    | none => exact Placement.empty suit.isSome tiles
    | some pair =>
      rw [show (some pair).elim 0 Pair.tiles = Multiset.replicate 2 pair.tile from pair.tiles_eq_replicate]
      exact Placement.single (support pair.tile (Multiset.mem_add.mpr (.inl (by
        simp [Pair.tiles_eq_replicate])))) 0 1
  have hc := Placement.ofCandidates candidates fun c hm =>
    regionCandidate suit c fun tile ht =>
      support tile (Multiset.mem_add.mpr (.inr (mem_candidateTiles hm ht)))
  have placed := hp.add hc
  simp only [Nat.zero_add, Nat.add_zero] at placed
  obtain ⟨missing, h⟩ := placed.toLocalTarget hand occupied 0 tiles.length (by simp) capacity
  rw [(h.materialize (regionTiles_nodup suit)).2.2.2]
  exact h

def CoreRegionCosts (hand : Hand) (occupied : Multiset Tile)
    (suit : Option Suit) (melds heads missing : Nat) : Prop :=
  ∃ (pair : Option Pair) (candidates : List MentsuCandidate),
    let target := pair.elim 0 Pair.tiles + MentsuCandidateList.tiles candidates
    candidates.length = melds ∧ (pair.isSome = true ↔ heads = 1) ∧
    (∀ tile ∈ target, tile ∈ regionTiles suit) ∧
    (∀ tile ∈ regionTiles suit, target.count tile + occupied.count tile ≤ copiesPerTile) ∧
    countDeficit hand.counts (TileCounts.ofMultiset target) = missing

/-- Each regional cell is the minimum deficit of capacity-valid Core targets. -/
theorem localCosts_core_minimum (hand : Hand) (occupied : Multiset Tile)
    (suit : Option Suit) (maxMelds melds heads : Nat)
    (hMax : maxMelds ≤ 4) (hMelds : melds ≤ maxMelds) (hHeads : heads ≤ 1) :
    IsMinimumCost (CoreRegionCosts hand occupied suit melds heads)
      (localCosts hand occupied (regionTiles suit) suit.isSome maxMelds)[melds * 2 + heads]! := by
  refine (congrArg (fun costs => IsMinimumCost costs _) ?_).mp
    (localCosts_positional_minimum hand occupied (regionTiles suit) suit.isSome
      maxMelds melds heads hMax hMelds hHeads)
  funext missing
  apply propext
  constructor
  · rintro ⟨target, h⟩
    obtain ⟨pair, candidates, hm, hp, ht, hs, hc, hd⟩ := h.toCoreOfRegion suit hHeads
    refine ⟨pair, candidates, hm, hp, ?_⟩
    rw [ht]
    refine ⟨?_, hc, hd⟩
    intro tile hTile
    by_contra hNotMem
    exact (Multiset.count_ne_zero.mpr hTile) (hs tile hNotMem)
  · rintro ⟨pair, candidates, hm, hp, hs, hc, hd⟩
    have h := LocalTarget.ofCoreOfRegion hand occupied suit pair candidates hs hc
    have hPair : (if pair.isSome then 1 else 0) = heads := by
      cases pair <;> simp at hp ⊢ <;> omega
    exact ⟨_, by simpa only [hm, hPair, hd] using h⟩

private theorem foldRegionalCosts_minimum (hand : Hand) (occupied : Multiset Tile)
    (maxMelds : Nat) (hMax : maxMelds ≤ 4) (regions : List (Option Suit))
    (table : Array (Option Nat)) (costs : Nat → Nat → Nat → Prop)
    (hTable : ∀ m p, m ≤ maxMelds → p ≤ 1 → IsMinimumCost (costs m p) table[m * 2 + p]!) :
    ∀ m p, m ≤ maxMelds → p ≤ 1 →
      IsMinimumCost
        ((regions.foldl (fun left suit =>
          CombinedCosts left (CoreRegionCosts hand occupied suit)) costs) m p)
        (regions.foldl (fun left suit =>
          combine left (localCosts hand occupied (regionTiles suit) suit.isSome maxMelds)
            maxMelds) table)[m * 2 + p]! := by
  induction regions generalizing table costs with
  | nil => exact hTable
  | cons suit rest ih =>
    apply ih
    intro m p hm hp
    exact combine_minimum _ _ maxMelds m p hMax hm hp hTable
      (fun m p hm hp => localCosts_core_minimum hand occupied suit maxMelds m p hMax hm hp)

def CoreRegionsCosts (hand : Hand) (occupied : Multiset Tile)
    (regions : List (Option Suit)) : Nat → Nat → Nat → Prop :=
  regions.foldl (fun left suit => CombinedCosts left (CoreRegionCosts hand occupied suit))
    (fun m p c => m = 0 ∧ p = 0 ∧ c = 0)

/-- The uncached search computes the minimum over four regional Core targets with
    the required combined meld and head counts. -/
theorem minimumSearch_core_regions (fixed : List Shanten.Capacity.FixedMeld) (hand : Hand) :
    ∃ result : Option Nat,
      IsMinimumCost (CoreRegionsCosts hand (Shanten.Capacity.fixedTiles fixed)
        (Suit.all.map some ++ [none]) (4 - hand.fixedMelds) 1) result ∧
      minimumSearch fixed hand = result.map (fun missing => (missing : Int) - 1) := by
  let maxMelds := 4 - hand.fixedMelds
  let initial := (Array.replicate 10 (none : Option Nat)).set! 0 (some 0)
  have hMax : maxMelds ≤ 4 := Nat.sub_le ..
  have hInit (m p : Nat) (hm : m ≤ maxMelds) (hp : p ≤ 1) :
      IsMinimumCost (fun c => m = 0 ∧ p = 0 ∧ c = 0) initial[m * 2 + p]! := by
    have hi : m * 2 + p < 10 := by omega
    by_cases hz : m * 2 + p = 0
    · have hm0 : m = 0 := by omega
      have hp0 : p = 0 := by omega
      subst m p
      simp [initial, IsMinimumCost]
    · simp [initial, Ne.symm hz, hi, IsMinimumCost]
      omega
  have h := foldRegionalCosts_minimum hand (Shanten.Capacity.fixedTiles fixed) maxMelds hMax
    (Suit.all.map some ++ [none]) initial _ hInit maxMelds 1 (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨_, h, rfl⟩

end Shanten.Experimental.SuitDP
