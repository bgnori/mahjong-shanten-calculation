module

public import Shanten.Capacity.Basic

@[expose] public section

/-!
# Experimental suit-by-suit mentsu calculation

This implementation assumes a separately validated 13- or 14-tile-equivalent
input. Its equivalence to the capacity-aware specification is not yet proved.
-/

namespace Shanten.Experimental.SuitDP

open MahjongDomain Shanten.Capacity

def stateIndex (melds pair previous older : Nat) : Nat :=
  ((melds * 2 + pair) * 5 + previous) * 5 + older

private theorem mulFiveAdd_injective (left right leftDigit rightDigit : Nat)
    (hLeft : leftDigit < 5) (hRight : rightDigit < 5)
    (h : left * 5 + leftDigit = right * 5 + rightDigit) :
    left = right ∧ leftDigit = rightDigit := by
  have hMod := congrArg (fun value : Nat => value % 5) h
  have hDigits : leftDigit = rightDigit := by
    simp [Nat.add_mod] at hMod
    rw [Nat.mod_eq_of_lt hLeft, Nat.mod_eq_of_lt hRight] at hMod
    exact hMod
  subst rightDigit
  exact ⟨by omega, rfl⟩

private theorem mulTwoAdd_injective (left right leftDigit rightDigit : Nat)
    (hLeft : leftDigit < 2) (hRight : rightDigit < 2)
    (h : left * 2 + leftDigit = right * 2 + rightDigit) :
    left = right ∧ leftDigit = rightDigit := by
  have hMod := congrArg (fun value : Nat => value % 2) h
  have hDigits : leftDigit = rightDigit := by
    simp [Nat.add_mod] at hMod
    rw [Nat.mod_eq_of_lt hLeft, Nat.mod_eq_of_lt hRight] at hMod
    exact hMod
  subst rightDigit
  exact ⟨by omega, rfl⟩

structure StateKey where
  melds : Nat
  pair : Nat
  previous : Nat
  older : Nat

theorem stateIndex_lt_250 (key : StateKey)
    (hMelds : key.melds ≤ 4) (hPair : key.pair ≤ 1)
    (hPrevious : key.previous ≤ 4) (hOlder : key.older ≤ 4) :
    stateIndex key.melds key.pair key.previous key.older < 250 := by
  unfold stateIndex
  omega

theorem stateIndex_injective
    (left right : StateKey)
    (hLeftMelds : left.melds ≤ 4) (hLeftPair : left.pair ≤ 1)
    (hLeftPrevious : left.previous ≤ 4) (hLeftOlder : left.older ≤ 4)
    (hRightMelds : right.melds ≤ 4) (hRightPair : right.pair ≤ 1)
    (hRightPrevious : right.previous ≤ 4) (hRightOlder : right.older ≤ 4)
    (hIndex : stateIndex left.melds left.pair left.previous left.older =
      stateIndex right.melds right.pair right.previous right.older) :
    left = right := by
  cases left with
  | mk leftMelds leftPair leftPrevious leftOlder =>
    cases right with
    | mk rightMelds rightPair rightPrevious rightOlder =>
      simp only at hLeftMelds hLeftPair hLeftPrevious hLeftOlder
      simp only at hRightMelds hRightPair hRightPrevious hRightOlder
      change (((leftMelds * 2 + leftPair) * 5 + leftPrevious) * 5 + leftOlder) =
        (((rightMelds * 2 + rightPair) * 5 + rightPrevious) * 5 + rightOlder) at hIndex
      obtain ⟨hOuter, hOlder⟩ := mulFiveAdd_injective
        (((leftMelds * 2 + leftPair) * 5 + leftPrevious))
        (((rightMelds * 2 + rightPair) * 5 + rightPrevious))
        leftOlder rightOlder (by omega) (by omega) hIndex
      subst rightOlder
      obtain ⟨hMiddle, hPrevious⟩ := mulFiveAdd_injective
        (leftMelds * 2 + leftPair) (rightMelds * 2 + rightPair)
        leftPrevious rightPrevious (by omega) (by omega) hOuter
      subst rightPrevious
      obtain ⟨hMelds, hPair⟩ := mulTwoAdd_injective leftMelds rightMelds
        leftPair rightPair (by omega) (by omega) hMiddle
      subst rightMelds
      subst rightPair
      rfl

def minInsert (table : Array (Option Nat)) (index value : Nat) :
    Array (Option Nat) :=
  match table[index]! with
  | none => table.set! index (some value)
  | some old => table.set! index (some (min old value))

theorem minInsert_at (table : Array (Option Nat)) (index value : Nat)
    (hindex : index < table.size) :
    (minInsert table index value)[index]! =
      some (match table[index]! with
        | none => value
        | some old => min old value) := by
  unfold minInsert
  split <;> simp [hindex]

theorem minInsert_away (table : Array (Option Nat)) (index value other : Nat)
    (hne : other ≠ index) :
    (minInsert table index value)[other]! = table[other]! := by
  unfold minInsert
  split
  · exact Array.getElem!_set!_ne table index other _ (Ne.symm hne)
  · exact Array.getElem!_set!_ne table index other _ (Ne.symm hne)

structure Choice where
  starts : Nat
  triplet : Nat
  head : Nat

@[inline] def Choice.targetCount (choice : Choice) (key : StateKey) : Nat :=
  choice.starts + key.previous + key.older + 3 * choice.triplet + 2 * choice.head

@[inline] def Choice.nextKey (choice : Choice) (key : StateKey) : StateKey :=
  ⟨key.melds + choice.starts + choice.triplet, key.pair + choice.head,
    choice.starts, key.previous⟩

def Choice.Legal (choice : Choice) (key : StateKey) (fixed maxMelds : Nat)
    (canStart : Bool) : Prop :=
  (canStart = false → choice.starts = 0) ∧
    choice.triplet ≤ 1 ∧ (choice.nextKey key).pair ≤ 1 ∧
    (choice.nextKey key).melds ≤ maxMelds ∧
    choice.targetCount key + fixed ≤ copiesPerTile

@[inline] def startsMax (key : StateKey) (available maxMelds : Nat)
    (canStart : Bool) : Nat :=
  if canStart then min available (maxMelds - key.melds) else 0

@[inline] def tripletLimit (key : StateKey) (available maxMelds starts : Nat) : Nat :=
  if available - starts ≥ 3 && key.melds + starts < maxMelds then 2 else 1

@[inline] def headLimit (key : StateKey) (available starts triplet : Nat) : Nat :=
  if key.pair == 0 && available - (starts + 3 * triplet) ≥ 2 then 2 else 1

/-- The nested loop bounds enumerate exactly the legal choices from a bounded state. -/
theorem choice_legal_iff (choice : Choice) (key : StateKey)
    (fixed maxMelds : Nat) (canStart : Bool)
    (hMelds : key.melds ≤ maxMelds) (hPair : key.pair ≤ 1) :
    let carried := key.previous + key.older + fixed
    let available := copiesPerTile - carried
    (carried ≤ copiesPerTile ∧
      choice.starts < startsMax key available maxMelds canStart + 1 ∧
      choice.triplet < tripletLimit key available maxMelds choice.starts ∧
      choice.head < headLimit key available choice.starts choice.triplet) ↔
      choice.Legal key fixed maxMelds canStart := by
  dsimp [Choice.Legal, Choice.targetCount, Choice.nextKey, startsMax, tripletLimit, headLimit,
    copiesPerTile]
  cases canStart <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      false_implies, true_implies, true_and, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Nat.lt_succ_iff, Nat.le_min] <;>
    split <;> split <;> omega

theorem Choice.nextKey_bounds (choice : Choice) (key : StateKey)
    (h : choice.Legal key fixed maxMelds canStart)
    (hMax : maxMelds ≤ 4) :
    (choice.nextKey key).melds ≤ 4 ∧ (choice.nextKey key).pair ≤ 1 ∧
      (choice.nextKey key).previous ≤ 4 ∧ (choice.nextKey key).older ≤ 4 := by
  rcases h with ⟨_, _, pair, melds, capacity⟩
  simp only [Choice.nextKey, Choice.targetCount, copiesPerTile] at *
  exact ⟨by omega, pair, by omega, by omega⟩

/-- A reachable minimum, or evidence that no cost is reachable. -/
def IsMinimumCost (costs : Nat → Prop) : Option Nat → Prop
  | none => ∀ cost, ¬ costs cost
  | some best => costs best ∧ ∀ cost, costs cost → best ≤ cost

theorem minInsert_preserves_minimum {costs : Nat → Prop} {table : Array (Option Nat)}
    {index : Nat} (hIndex : index < table.size)
    (hMin : IsMinimumCost costs table[index]!) (value : Nat) :
    IsMinimumCost (fun cost => costs cost ∨ cost = value) (minInsert table index value)[index]! := by
  rw [minInsert_at table index value hIndex]
  cases hEntry : table[index]! with
  | none =>
    rw [hEntry] at hMin
    exact ⟨Or.inr rfl, fun cost hCost => by
      rcases hCost with hCost | rfl
      · exact (hMin cost hCost).elim
      · exact Nat.le_refl _⟩
  | some best =>
    rw [hEntry] at hMin
    change IsMinimumCost (fun cost => costs cost ∨ cost = value) (some (min best value))
    refine ⟨?_, ?_⟩
    · by_cases h : best ≤ value
      · rw [Nat.min_eq_left h]
        exact Or.inl hMin.1
      · have hLe : value ≤ best := by omega
        rw [Nat.min_eq_right hLe]
        exact Or.inr rfl
    · intro cost hCost
      rcases hCost with hCost | rfl
      · exact (Nat.min_le_left ..).trans (hMin.2 cost hCost)
      · exact Nat.min_le_right ..

def IncomingCosts (costs : StateKey → Nat → Prop) (held fixed maxMelds : Nat)
    (canStart : Bool) (next : StateKey) (total : Nat) : Prop :=
  ∃ key, ∃ choice : Choice, ∃ cost, costs key cost ∧ choice.Legal key fixed maxMelds canStart ∧
    choice.nextKey key = next ∧ total = cost + (choice.targetCount key - held)

/-- Discarding nonminimal prefixes does not change the minimum at any successor. -/
theorem incomingCosts_minimum_iff
    {costs : StateKey → Nat → Prop} {table : StateKey → Option Nat}
    (hTable : ∀ key, IsMinimumCost (costs key) (table key))
    (held fixed maxMelds : Nat) (canStart : Bool) (next : StateKey) (result : Option Nat) :
    IsMinimumCost (IncomingCosts (fun key cost => table key = some cost)
      held fixed maxMelds canStart next) result ↔
    IsMinimumCost (IncomingCosts costs held fixed maxMelds canStart next) result := by
  let kept := IncomingCosts (fun key cost => table key = some cost) held fixed maxMelds canStart next
  let all := IncomingCosts costs held fixed maxMelds canStart next
  change IsMinimumCost kept result ↔ IsMinimumCost all result
  have included (total : Nat) : kept total → all total := by
    rintro ⟨key, choice, cost, hCost, hLegal, hNext, hTotal⟩
    have hBest := hTable key
    rw [hCost] at hBest
    exact ⟨key, choice, cost, hBest.1, hLegal, hNext, hTotal⟩
  have dominates (total : Nat) : all total → ∃ cheaper, kept cheaper ∧ cheaper ≤ total := by
    rintro ⟨key, choice, cost, hCost, hLegal, hNext, rfl⟩
    have hBest := hTable key
    cases hEntry : table key with
    | none =>
      rw [hEntry] at hBest
      exact (hBest cost hCost).elim
    | some best =>
      rw [hEntry] at hBest
      exact ⟨_, ⟨key, choice, best, hEntry, hLegal, hNext, rfl⟩,
        Nat.add_le_add_right (hBest.2 cost hCost) _⟩
  cases result with
  | none =>
    exact ⟨fun h total hAll => by
      obtain ⟨cheaper, hKept, _⟩ := dominates total hAll
      exact h cheaper hKept, fun h total hKept => h total (included total hKept)⟩
  | some best =>
    constructor
    · rintro ⟨hBest, hLower⟩
      refine ⟨included best hBest, fun total hAll => ?_⟩
      obtain ⟨cheaper, hKept, hLe⟩ := dominates total hAll
      exact (hLower cheaper hKept).trans hLe
    · rintro ⟨hBest, hLower⟩
      obtain ⟨cheaper, hKept, hLe⟩ := dominates best hBest
      have hEq := Nat.le_antisymm hLe (hLower cheaper (included cheaper hKept))
      exact ⟨hEq ▸ hKept, fun total hTotal => hLower total (included total hTotal)⟩

def scanCosts (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (canStart : Nat → Tile → Bool) (maxMelds : Nat) :
    Array (Option Nat) := Id.run do
  let mut states : Array (Option Nat) := Array.replicate 250 none
  states := states.set! (stateIndex 0 0 0 0) (some 0)
  let mut active : List StateKey := [⟨0, 0, 0, 0⟩]
  let mut position := 0
  for tile in tiles do
    let mut next : Array (Option Nat) := Array.replicate 250 none
    let mut nextActive : List StateKey := []
    let held := hand.counts tile
    let fixed := occupied.count tile
    let sequenceAllowed := canStart position tile
    for key in active do
      match states[stateIndex key.melds key.pair key.previous key.older]! with
      | none => panic! "active suit DP state has no cost"
      | some cost =>
          let carried := key.previous + key.older + fixed
          if carried ≤ copiesPerTile then
            let available := copiesPerTile - carried
            for starts in [:startsMax key available maxMelds sequenceAllowed + 1] do
              for triplet in [:tripletLimit key available maxMelds starts] do
                for head in [:headLimit key available starts triplet] do
                  let choice : Choice := ⟨starts, triplet, head⟩
                  let target := choice.targetCount key
                  let newCost := cost + (target - held)
                  let newKey := choice.nextKey key
                  let index := stateIndex newKey.melds newKey.pair newKey.previous newKey.older
                  if next[index]!.isNone then
                    nextActive := newKey :: nextActive
                  next := minInsert next index newCost
    states := next
    active := nextActive
    position := position + 1
  let mut result : Array (Option Nat) := Array.replicate 10 none
  for melds in [:maxMelds + 1] do
    for pair in [:2] do
      result := result.set! (melds * 2 + pair) states[stateIndex melds pair 0 0]!
  return result

def localCosts (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (sequences : Bool) (maxMelds : Nat) :
    Array (Option Nat) :=
  scanCosts hand occupied tiles
    (fun position _ => sequences && position + 2 < tiles.length) maxMelds

def combine (left right : Array (Option Nat)) (maxMelds : Nat) :
    Array (Option Nat) := Id.run do
  let mut result : Array (Option Nat) := Array.replicate 10 none
  for leftMelds in [:maxMelds + 1] do
    for leftPair in [:2] do
      match left[leftMelds * 2 + leftPair]! with
      | none => pure ()
      | some leftCost =>
          for rightMelds in [:maxMelds + 1 - leftMelds] do
            for rightPair in [:2 - leftPair] do
              match right[rightMelds * 2 + rightPair]! with
              | none => pure ()
              | some rightCost =>
                  result := minInsert result
                    ((leftMelds + rightMelds) * 2 + leftPair + rightPair)
                    (leftCost + rightCost)
  return result

/-- Experimental: requires valid input and has no specification-equivalence proof yet. -/
def minimumSearch (fixed : List FixedMeld) (hand : Hand) : Option Int := Id.run do
  let maxMelds := 4 - hand.fixedMelds
  let occupied := fixedTiles fixed
  let mut total : Array (Option Nat) := Array.replicate 10 none
  total := total.set! 0 (some 0)
  for suit in Suit.all do
    let tiles := List.ofFn fun rank : Rank => Tile.suited suit rank
    total := combine total (localCosts hand occupied tiles true maxMelds) maxMelds
  let honors := List.ofFn fun rank : Honor => Tile.honor rank
  total := combine total (localCosts hand occupied honors false maxMelds) maxMelds
  return (total[maxMelds * 2 + 1]!).map fun missing => (missing : Int) - 1

end Shanten.Experimental.SuitDP
