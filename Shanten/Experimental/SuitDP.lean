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

private theorem minimum_iff_of_dominates {kept all : Nat → Prop} (result : Option Nat)
    (included : ∀ total, kept total → all total)
    (dominates : ∀ total, all total → ∃ cheaper, kept cheaper ∧ cheaper ≤ total) :
    IsMinimumCost kept result ↔ IsMinimumCost all result := by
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
  exact minimum_iff_of_dominates result included dominates

@[inline] def foldRange (stop : Nat) (init : α) (f : α → Nat → α) : α :=
  forIn (m := Id) ([:stop] : Std.Legacy.Range) init fun i acc => pure (.yield (f acc i))

private theorem foldRange_eq (stop : Nat) (init : α) (f : α → Nat → α) :
    foldRange stop init f = (List.range stop).foldl f init := by
  simp [foldRange, List.range_eq_range']
  rfl

@[inline] def foldChoices (key : StateKey) (fixed maxMelds : Nat) (canStart : Bool)
    (init : α) (f : α → Choice → α) : α :=
  let carried := key.previous + key.older + fixed
  if carried ≤ copiesPerTile then
    let available := copiesPerTile - carried
    foldRange (startsMax key available maxMelds canStart + 1) init fun acc starts =>
      foldRange (tripletLimit key available maxMelds starts) acc fun acc triplet =>
        foldRange (headLimit key available starts triplet) acc fun acc head =>
          f acc ⟨starts, triplet, head⟩
  else init

private def choices (key : StateKey) (fixed maxMelds : Nat) (canStart : Bool) : List Choice :=
  let carried := key.previous + key.older + fixed
  if carried ≤ copiesPerTile then
    let available := copiesPerTile - carried
    (List.range (startsMax key available maxMelds canStart + 1)).flatMap fun starts =>
      (List.range (tripletLimit key available maxMelds starts)).flatMap fun triplet =>
        (List.range (headLimit key available starts triplet)).map fun head =>
          ⟨starts, triplet, head⟩
  else []

private theorem foldChoices_eq (key : StateKey) (fixed maxMelds : Nat) (canStart : Bool)
    (init : α) (f : α → Choice → α) :
    foldChoices key fixed maxMelds canStart init f =
      (choices key fixed maxMelds canStart).foldl f init := by
  simp only [foldChoices, choices]
  split <;> simp [foldRange_eq, List.foldl_flatMap, List.foldl_map]

private theorem mem_choices_iff (key : StateKey) (fixed maxMelds : Nat) (canStart : Bool)
    (hMelds : key.melds ≤ maxMelds) (hPair : key.pair ≤ 1) (choice : Choice) :
    choice ∈ choices key fixed maxMelds canStart ↔ choice.Legal key fixed maxMelds canStart := by
  have hLegal := choice_legal_iff choice key fixed maxMelds canStart hMelds hPair
  dsimp only at hLegal
  rw [← hLegal]
  cases choice
  simp only [choices]
  split <;> simp_all [List.mem_flatMap, List.mem_map, List.mem_range]

structure Frontier where
  costs : Array (Option Nat)
  active : List StateKey
  deriving Inhabited

@[inline] def StateKey.index (key : StateKey) : Nat :=
  stateIndex key.melds key.pair key.previous key.older

def Frontier.empty : Frontier := ⟨Array.replicate 250 none, []⟩

@[inline] def Frontier.insert (frontier : Frontier) (key : StateKey) (cost : Nat) :
    Frontier :=
  let index := key.index
  let active := if frontier.costs[index]!.isNone then key :: frontier.active else frontier.active
  ⟨minInsert frontier.costs index cost, active⟩

def advance (frontier : Frontier) (held fixed maxMelds : Nat) (canStart : Bool) : Frontier :=
  frontier.active.foldl (init := Frontier.empty) fun next key =>
    match frontier.costs[key.index]! with
    | none => panic! "active suit DP state has no cost"
    | some cost =>
      foldChoices key fixed maxMelds canStart next fun acc choice =>
        acc.insert (choice.nextKey key) (cost + (choice.targetCount key - held))

def StateKey.Bounded (key : StateKey) (maxMelds : Nat) : Prop :=
  key.melds ≤ maxMelds ∧ key.pair ≤ 1 ∧ key.previous ≤ 4 ∧ key.older ≤ 4

structure Frontier.Represents (frontier : Frontier) (maxMelds : Nat)
    (reachable : StateKey → Nat → Prop) : Prop where
  size : frontier.costs.size = 250
  bounded : ∀ key ∈ frontier.active, key.Bounded maxMelds
  active_iff : ∀ key, key.Bounded maxMelds →
    (key ∈ frontier.active ↔ frontier.costs[key.index]!.isSome = true)
  minimum : ∀ key, key.Bounded maxMelds →
    IsMinimumCost (reachable key) frontier.costs[key.index]!

private theorem StateKey.Bounded.index_lt {key : StateKey} (h : key.Bounded maxMelds)
    (hMax : maxMelds ≤ 4) : key.index < 250 :=
  stateIndex_lt_250 key (h.1.trans hMax) h.2.1 h.2.2.1 h.2.2.2

private theorem StateKey.Bounded.index_ne {key other : StateKey}
    (h : key.Bounded maxMelds) (hOther : other.Bounded maxMelds)
    (hMax : maxMelds ≤ 4) (hne : key ≠ other) : key.index ≠ other.index :=
  fun he => hne (stateIndex_injective key other (h.1.trans hMax) h.2.1 h.2.2.1 h.2.2.2
    (hOther.1.trans hMax) hOther.2.1 hOther.2.2.1 hOther.2.2.2 he)

private theorem Frontier.empty_represents (maxMelds : Nat) (hMax : maxMelds ≤ 4) :
    Frontier.empty.Represents maxMelds (fun _ _ => False) := by
  constructor
  · simp [Frontier.empty]
  · simp [Frontier.empty]
  · intro key hKey
    have hi := hKey.index_lt hMax
    simp [Frontier.empty, hi]
  · intro key hKey
    have hi := hKey.index_lt hMax
    simp [Frontier.empty, hi, IsMinimumCost]

private theorem Frontier.Represents.insert {frontier : Frontier} {reachable : StateKey → Nat → Prop}
    {key : StateKey} (h : frontier.Represents maxMelds reachable)
    (hKey : key.Bounded maxMelds) (hMax : maxMelds ≤ 4) (cost : Nat) :
    (frontier.insert key cost).Represents maxMelds
      (fun other value => reachable other value ∨ (other, value) = (key, cost)) := by
  have hi : key.index < frontier.costs.size := h.size ▸ hKey.index_lt hMax
  constructor
  · simp only [Frontier.insert, minInsert]
    split <;> simpa using h.size
  · intro other
    simp only [Frontier.insert]
    split
    · simp only [List.mem_cons]
      rintro (rfl | hm)
      · exact hKey
      · exact h.bounded _ hm
    · exact h.bounded _
  · intro other hOther
    change other ∈ (if frontier.costs[key.index]!.isNone then key :: frontier.active
      else frontier.active) ↔ (minInsert frontier.costs key.index cost)[other.index]!.isSome = true
    by_cases he : other = key
    · subst other
      rw [minInsert_at frontier.costs key.index cost hi]
      have hm := h.active_iff key hKey
      cases hc : frontier.costs[key.index]! <;> simp_all
    · rw [minInsert_away _ _ _ _ (hOther.index_ne hKey hMax he)]
      split <;> simpa [he] using h.active_iff other hOther
  · intro other hOther
    change IsMinimumCost _ (minInsert frontier.costs key.index cost)[other.index]!
    by_cases he : other = key
    · subst other
      simpa using minInsert_preserves_minimum hi (h.minimum key hKey) cost
    · rw [minInsert_away _ _ _ _ (hOther.index_ne hKey hMax he)]
      simpa [he] using h.minimum other hOther

private theorem Frontier.foldCandidates_represents (candidates : List (StateKey × Nat))
    (frontier : Frontier) {reachable : StateKey → Nat → Prop}
    (h : frontier.Represents maxMelds reachable) (hMax : maxMelds ≤ 4)
    (hKeys : ∀ item ∈ candidates, item.1.Bounded maxMelds) :
    (candidates.foldl (fun acc item => acc.insert item.1 item.2) frontier).Represents maxMelds
      (fun key cost => reachable key cost ∨ (key, cost) ∈ candidates) := by
  induction candidates generalizing frontier reachable with
  | nil => simpa using h
  | cons item tail ih =>
    have hStep := h.insert (hKeys item (List.mem_cons_self ..)) hMax item.2
    have hTail := ih (frontier.insert item.1 item.2) hStep
      (fun entry hm => hKeys entry (List.mem_cons_of_mem _ hm))
    simpa [List.foldl_cons, List.mem_cons, or_assoc] using hTail

private def candidatesFor (frontier : Frontier) (held fixed maxMelds : Nat) (canStart : Bool)
    (key : StateKey) : List (StateKey × Nat) :=
  match frontier.costs[key.index]! with
  | none => []
  | some cost => (choices key fixed maxMelds canStart).map fun choice =>
    (choice.nextKey key, cost + (choice.targetCount key - held))

private theorem advance_eq_foldCandidates (frontier : Frontier) (held fixed maxMelds : Nat)
    (canStart : Bool) {reachable : StateKey → Nat → Prop}
    (h : frontier.Represents maxMelds reachable) :
    advance frontier held fixed maxMelds canStart =
      (frontier.active.flatMap (candidatesFor frontier held fixed maxMelds canStart)).foldl
        (fun acc item => acc.insert item.1 item.2) Frontier.empty := by
  unfold advance
  rw [List.foldl_flatMap]
  generalize Frontier.empty = init
  generalize hKeys : frontier.active = keys
  have hMem (key : StateKey) (hm : key ∈ keys) : key ∈ frontier.active := hKeys ▸ hm
  clear hKeys
  induction keys generalizing init with
  | nil => rfl
  | cons key rest ih =>
    simp only [List.foldl_cons]
    have hm := hMem key (List.mem_cons_self ..)
    have hs := (h.active_iff key (h.bounded key hm)).mp hm
    cases hc : frontier.costs[key.index]! with
    | none => simp [hc] at hs
    | some cost =>
      simp only [hc, candidatesFor, foldChoices_eq, List.foldl_map] at ih ⊢
      exact ih _ (fun other hm => hMem other (List.mem_cons_of_mem _ hm))

/-- The executable rank step stores exactly the reachable minima for the next rank. -/
theorem advance_represents (frontier : Frontier) (held fixed maxMelds : Nat)
    (canStart : Bool) {reachable : StateKey → Nat → Prop}
    (h : frontier.Represents maxMelds reachable) (hMax : maxMelds ≤ 4)
    (hBound : ∀ key cost, reachable key cost → key.Bounded maxMelds) :
    (advance frontier held fixed maxMelds canStart).Represents maxMelds
      (IncomingCosts reachable held fixed maxMelds canStart) := by
  let candidates := frontier.active.flatMap (candidatesFor frontier held fixed maxMelds canStart)
  have hMem (key : StateKey) (cost : Nat) :
      (key, cost) ∈ candidates ↔
        IncomingCosts (fun prev value => prev ∈ frontier.active ∧
          frontier.costs[prev.index]! = some value) held fixed maxMelds canStart key cost := by
    simp only [candidates, List.mem_flatMap, IncomingCosts]
    apply exists_congr
    intro prev
    constructor
    · rintro ⟨ha, hm⟩
      have hb := h.bounded prev ha
      unfold candidatesFor at hm
      cases hc : frontier.costs[prev.index]! with
      | none => simp [hc] at hm
      | some best =>
        obtain ⟨choice, hChoice, he⟩ := List.mem_map.mp (by simpa only [hc] using hm)
        exact ⟨choice, best, ⟨ha, rfl⟩,
          (mem_choices_iff prev fixed maxMelds canStart hb.1 hb.2.1 choice).mp hChoice,
          (Prod.mk.inj he).1, (Prod.mk.inj he).2.symm⟩
    · rintro ⟨choice, best, ⟨ha, hc⟩, hLegal, he, hCost⟩
      have hb := h.bounded prev ha
      refine ⟨ha, ?_⟩
      simp only [candidatesFor, hc, List.mem_map]
      exact ⟨choice,
        (mem_choices_iff prev fixed maxMelds canStart hb.1 hb.2.1 choice).mpr hLegal,
        Prod.ext he hCost.symm⟩
  have hCandidates : ∀ item ∈ candidates, item.1.Bounded maxMelds := by
    rintro ⟨key, cost⟩ hm
    obtain ⟨prev, choice, _, _, hLegal, rfl, _⟩ := (hMem key cost).mp hm
    exact ⟨hLegal.2.2.2.1, (choice.nextKey_bounds prev hLegal hMax).2⟩
  have hFold := Frontier.foldCandidates_represents candidates Frontier.empty
    (Frontier.empty_represents maxMelds hMax) hMax hCandidates
  rw [← advance_eq_foldCandidates frontier held fixed maxMelds canStart h] at hFold
  classical
  let old := fun key => if key ∈ frontier.active then frontier.costs[key.index]! else none
  have hOld (key : StateKey) : IsMinimumCost (reachable key) (old key) := by
    by_cases hb : key.Bounded maxMelds
    · by_cases ha : key ∈ frontier.active
      · simpa [old, ha] using h.minimum key hb
      · have hc : frontier.costs[key.index]! = none := by
          have hn := h.active_iff key hb
          cases he : frontier.costs[key.index]! <;> simp_all
        simpa [old, ha, hc] using h.minimum key hb
    · have ha : key ∉ frontier.active := fun ha => hb (h.bounded key ha)
      simp only [old, ite_eq_right ha, IsMinimumCost]
      exact fun cost hr => hb (hBound key cost hr)
  refine ⟨hFold.size, hFold.bounded, hFold.active_iff, fun key hb => ?_⟩
  apply (incomingCosts_minimum_iff hOld held fixed maxMelds canStart key _).mp
  have hRel : (fun cost => False ∨ (key, cost) ∈ candidates) =
      IncomingCosts (fun prev value => old prev = some value) held fixed maxMelds canStart key := by
    funext cost
    apply propext
    simp only [false_or, hMem]
    have eq : (fun prev value => prev ∈ frontier.active ∧
        frontier.costs[prev.index]! = some value) = (fun prev value => old prev = some value) := by
      funext prev value
      apply propext
      by_cases ha : prev ∈ frontier.active <;> simp [old, ha]
    rw [eq]
  rw [← hRel]
  exact hFold.minimum key hb

def scanFrontier (hand : Hand) (occupied : Multiset Tile)
    (canStart : Nat → Tile → Bool) (maxMelds : Nat) :
    List Tile → Nat → Frontier → Frontier
  | [], _, frontier => frontier
  | tile :: rest, position, frontier =>
    scanFrontier hand occupied canStart maxMelds rest (position + 1)
      (advance frontier (hand.counts tile) (occupied.count tile) maxMelds (canStart position tile))

def scanReachable (hand : Hand) (occupied : Multiset Tile)
    (canStart : Nat → Tile → Bool) (maxMelds : Nat) :
    List Tile → Nat → (StateKey → Nat → Prop) → StateKey → Nat → Prop
  | [], _, reachable => reachable
  | tile :: rest, position, reachable =>
    scanReachable hand occupied canStart maxMelds rest (position + 1)
      (IncomingCosts reachable (hand.counts tile) (occupied.count tile) maxMelds
        (canStart position tile))

theorem scanFrontier_represents (hand : Hand) (occupied : Multiset Tile)
    (canStart : Nat → Tile → Bool) (maxMelds : Nat) (tiles : List Tile) (position : Nat)
    (frontier : Frontier) {reachable : StateKey → Nat → Prop}
    (h : frontier.Represents maxMelds reachable) (hMax : maxMelds ≤ 4)
    (hBound : ∀ key cost, reachable key cost → key.Bounded maxMelds) :
    (scanFrontier hand occupied canStart maxMelds tiles position frontier).Represents maxMelds
      (scanReachable hand occupied canStart maxMelds tiles position reachable) := by
  induction tiles generalizing position frontier reachable with
  | nil => exact h
  | cons tile rest ih =>
    simp only [scanFrontier, scanReachable]
    apply ih _ _ (advance_represents frontier _ _ maxMelds _ h hMax hBound)
    rintro key _ ⟨prev, choice, _, _, hLegal, rfl, _⟩
    exact ⟨hLegal.2.2.2.1, (choice.nextKey_bounds prev hLegal hMax).2⟩

def startKey : StateKey := ⟨0, 0, 0, 0⟩

def Frontier.initial : Frontier := Frontier.empty.insert startKey 0

theorem Frontier.initial_represents (maxMelds : Nat) (hMax : maxMelds ≤ 4) :
    Frontier.initial.Represents maxMelds (fun key cost => (key, cost) = (startKey, 0)) := by
  have hKey : startKey.Bounded maxMelds := ⟨Nat.zero_le _, by decide, by decide, by decide⟩
  simpa [Frontier.initial] using (Frontier.empty_represents maxMelds hMax).insert hKey hMax 0

def scanCosts (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (canStart : Nat → Tile → Bool) (maxMelds : Nat) :
    Array (Option Nat) :=
  let frontier := scanFrontier hand occupied canStart maxMelds tiles 0 Frontier.initial
  Array.ofFn fun index : Fin 10 =>
    let melds := index.val / 2
    if melds ≤ maxMelds then frontier.costs[stateIndex melds (index.val % 2) 0 0]!
    else none

theorem scanCosts_minimum (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (canStart : Nat → Tile → Bool) (maxMelds melds pair : Nat)
    (hMax : maxMelds ≤ 4) (hMelds : melds ≤ maxMelds) (hPair : pair ≤ 1) :
    IsMinimumCost
      (scanReachable hand occupied canStart maxMelds tiles 0
        (fun key cost => (key, cost) = (startKey, 0)) ⟨melds, pair, 0, 0⟩)
      (scanCosts hand occupied tiles canStart maxMelds)[melds * 2 + pair]! := by
  have hStart : ∀ key cost, (key, cost) = (startKey, 0) → key.Bounded maxMelds := by
    rintro key _ he
    rw [(Prod.mk.inj he).1]
    exact ⟨Nat.zero_le _, by decide, by decide, by decide⟩
  have h := scanFrontier_represents hand occupied canStart maxMelds tiles 0 Frontier.initial
    (Frontier.initial_represents maxMelds hMax) hMax hStart
  have hDiv : (melds * 2 + pair) / 2 = melds := by omega
  have hMod : (melds * 2 + pair) % 2 = pair := by omega
  have hIndex : melds * 2 + pair < (scanCosts hand occupied tiles canStart maxMelds).size := by
    simp only [scanCosts, Array.size_ofFn]
    omega
  rw [getElem!_pos (scanCosts hand occupied tiles canStart maxMelds) _ hIndex]
  simpa [scanCosts, hDiv, hMod, hMelds, StateKey.index] using
    h.minimum ⟨melds, pair, 0, 0⟩ ⟨hMelds, hPair, Nat.zero_le _, Nat.zero_le _⟩

def localCosts (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (sequences : Bool) (maxMelds : Nat) :
    Array (Option Nat) :=
  scanCosts hand occupied tiles
    (fun position _ => sequences && position + 2 < tiles.length) maxMelds

def combine (left right : Array (Option Nat)) (maxMelds : Nat) :
    Array (Option Nat) :=
  foldRange (maxMelds + 1) (Array.replicate 10 none) fun result leftMelds =>
    foldRange 2 result fun result leftPair =>
      match left[leftMelds * 2 + leftPair]! with
      | none => result
      | some leftCost =>
        foldRange (maxMelds + 1 - leftMelds) result fun result rightMelds =>
          foldRange (2 - leftPair) result fun result rightPair =>
            match right[rightMelds * 2 + rightPair]! with
            | none => result
            | some rightCost =>
              minInsert result ((leftMelds + rightMelds) * 2 + leftPair + rightPair)
                (leftCost + rightCost)

/-- Costs obtained by splitting the required melds and heads between two regions. -/
def CombinedCosts (left right : Nat → Nat → Nat → Prop) (melds heads cost : Nat) : Prop :=
  ∃ lm lp rm rp lc rc,
    lm + rm = melds ∧ lp + rp = heads ∧ left lm lp lc ∧ right rm rp rc ∧ lc + rc = cost

private def combineEntries (left right : Array (Option Nat)) (maxMelds : Nat) :
    List (Nat × Nat) :=
  (List.range (maxMelds + 1)).flatMap fun lm =>
    (List.range 2).flatMap fun lp =>
      match left[lm * 2 + lp]! with
      | none => []
      | some lc =>
        (List.range (maxMelds + 1 - lm)).flatMap fun rm =>
          (List.range (2 - lp)).filterMap fun rp =>
            right[rm * 2 + rp]!.map fun rc => ((lm + rm) * 2 + lp + rp, lc + rc)

private theorem combine_eq_foldEntries (left right : Array (Option Nat)) (maxMelds : Nat) :
    combine left right maxMelds =
      (combineEntries left right maxMelds).foldl
        (fun acc entry => minInsert acc entry.1 entry.2) (Array.replicate 10 none) := by
  simp only [combine, combineEntries, foldRange_eq, List.foldl_flatMap]
  congr 1
  funext acc lm
  congr 1
  funext acc lp
  cases hl : left[lm * 2 + lp]! with
  | none => rfl
  | some lc =>
    simp only [List.foldl_flatMap, List.foldl_filterMap]
    congr 1
    funext acc rm
    congr 1
    funext acc rp
    cases right[rm * 2 + rp]! <;> rfl

private theorem mem_combineEntries (left right : Array (Option Nat)) (maxMelds index cost : Nat) :
    (index, cost) ∈ combineEntries left right maxMelds ↔
      ∃ lm lp rm rp lc rc,
        lm ≤ maxMelds ∧ lp ≤ 1 ∧ rm < maxMelds + 1 - lm ∧ rp < 2 - lp ∧
        left[lm * 2 + lp]! = some lc ∧ right[rm * 2 + rp]! = some rc ∧
        (lm + rm) * 2 + lp + rp = index ∧ lc + rc = cost := by
  simp only [combineEntries, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨lm, hlm, lp, hlp, hm⟩
    cases hl : left[lm * 2 + lp]! with
    | none => simp [hl] at hm
    | some lc =>
      simp only [hl, List.mem_flatMap, List.mem_range, List.mem_filterMap,
        Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨rm, hrm, rp, hrp, rc, hr, hi, hc⟩ := hm
      exact ⟨lm, lp, rm, rp, lc, rc, by omega, by omega, hrm, hrp, hl, hr, hi, hc⟩
  · rintro ⟨lm, lp, rm, rp, lc, rc, hlm, hlp, hrm, hrp, hl, hr, hi, hc⟩
    refine ⟨lm, by omega, lp, by omega, ?_⟩
    simp only [hl, List.mem_flatMap, List.mem_range, List.mem_filterMap,
      Option.map_eq_some_iff, Prod.mk.injEq]
    exact ⟨rm, hrm, rp, hrp, rc, hr, hi, hc⟩

private theorem foldEntries_minimum (entries : List (Nat × Nat)) (table : Array (Option Nat))
    (index : Nat) {costs : Nat → Prop}
    (hMin : IsMinimumCost costs table[index]!)
    (hEntries : ∀ entry ∈ entries, entry.1 < table.size) :
    IsMinimumCost (fun cost => costs cost ∨ (index, cost) ∈ entries)
      (entries.foldl (fun acc entry => minInsert acc entry.1 entry.2) table)[index]! := by
  induction entries generalizing table costs with
  | nil => simpa using hMin
  | cons entry rest ih =>
    obtain ⟨i, value⟩ := entry
    have hStep : IsMinimumCost (fun cost => costs cost ∨ (index, cost) = (i, value))
        (minInsert table i value)[index]! := by
      by_cases hEq : index = i
      · subst index
        simpa using minInsert_preserves_minimum (hEntries (i, value) (by simp)) hMin value
      · simpa [minInsert_away _ _ _ _ hEq, hEq] using hMin
    have hSize : (minInsert table i value).size = table.size := by
      unfold minInsert
      split <;> simp
    have hTail := ih (minInsert table i value) hStep
      (fun entry hm => hSize ▸ hEntries entry (List.mem_cons_of_mem _ hm))
    simpa [List.foldl_cons, List.mem_cons, or_assoc, eq_comm] using hTail

private theorem combine_entries_minimum (left right : Array (Option Nat))
    (maxMelds melds heads : Nat) (hMax : maxMelds ≤ 4) (hMelds : melds ≤ maxMelds)
    (hHeads : heads ≤ 1) :
    IsMinimumCost
      (CombinedCosts (fun m p c => left[m * 2 + p]! = some c)
        (fun m p c => right[m * 2 + p]! = some c) melds heads)
      (combine left right maxMelds)[melds * 2 + heads]! := by
  rw [combine_eq_foldEntries]
  have hInit : IsMinimumCost (fun _ => False)
      (Array.replicate 10 (none : Option Nat))[melds * 2 + heads]! := by
    have hi : melds * 2 + heads < 10 := by omega
    simp [hi, IsMinimumCost]
  have hEntries : ∀ entry ∈ combineEntries left right maxMelds,
      entry.1 < (Array.replicate 10 (none : Option Nat)).size := by
    rintro ⟨index, cost⟩ hm
    obtain ⟨lm, lp, rm, rp, lc, rc, hlm, hlp, hrm, hrp, _, _, hi, _⟩ :=
      (mem_combineEntries left right maxMelds index cost).mp hm
    simp only [Array.size_replicate]
    omega
  have hFold := foldEntries_minimum (combineEntries left right maxMelds)
    (Array.replicate 10 none) (melds * 2 + heads) hInit hEntries
  refine (congrArg (fun costs => IsMinimumCost costs _) ?_).mp hFold
  funext cost
  apply propext
  simp only [false_or, mem_combineEntries, CombinedCosts]
  constructor
  · rintro ⟨lm, lp, rm, rp, lc, rc, hlm, hlp, hrm, hrp, hl, hr, hi, hc⟩
    exact ⟨lm, lp, rm, rp, lc, rc, by omega, by omega, hl, hr, hc⟩
  · rintro ⟨lm, lp, rm, rp, lc, rc, hm, hp, hl, hr, hc⟩
    exact ⟨lm, lp, rm, rp, lc, rc, by omega, by omega, by omega, by omega, hl, hr, by omega, hc⟩

/-- The executable merge computes the minimum over all valid splits, not just
    the splits whose input witnesses happen to be stored in the two tables. -/
theorem combine_minimum (left right : Array (Option Nat)) (maxMelds melds heads : Nat)
    {leftCosts rightCosts : Nat → Nat → Nat → Prop}
    (hMax : maxMelds ≤ 4) (hMelds : melds ≤ maxMelds) (hHeads : heads ≤ 1)
    (hLeft : ∀ m p, m ≤ maxMelds → p ≤ 1 →
      IsMinimumCost (leftCosts m p) left[m * 2 + p]!)
    (hRight : ∀ m p, m ≤ maxMelds → p ≤ 1 →
      IsMinimumCost (rightCosts m p) right[m * 2 + p]!) :
    IsMinimumCost (CombinedCosts leftCosts rightCosts melds heads)
      (combine left right maxMelds)[melds * 2 + heads]! := by
  apply (minimum_iff_of_dominates _ ?_ ?_).mp
    (combine_entries_minimum left right maxMelds melds heads hMax hMelds hHeads)
  · rintro cost ⟨lm, lp, rm, rp, lc, rc, hm, hp, hl, hr, hc⟩
    have hL := hLeft lm lp (by omega) (by omega)
    have hR := hRight rm rp (by omega) (by omega)
    rw [hl] at hL
    rw [hr] at hR
    exact ⟨lm, lp, rm, rp, lc, rc, hm, hp, hL.1, hR.1, hc⟩
  · rintro cost ⟨lm, lp, rm, rp, lc, rc, hm, hp, hl, hr, rfl⟩
    have hL := hLeft lm lp (by omega) (by omega)
    have hR := hRight rm rp (by omega) (by omega)
    cases hLCell : left[lm * 2 + lp]! with
    | none =>
      rw [hLCell] at hL
      exact (hL lc hl).elim
    | some lb =>
      rw [hLCell] at hL
      cases hRCell : right[rm * 2 + rp]! with
      | none =>
        rw [hRCell] at hR
        exact (hR rc hr).elim
      | some rb =>
        rw [hRCell] at hR
        exact ⟨lb + rb, ⟨lm, lp, rm, rp, lb, rb, hm, hp, hLCell, hRCell, rfl⟩,
          Nat.add_le_add (hL.2 lc hl) (hR.2 rc hr)⟩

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
