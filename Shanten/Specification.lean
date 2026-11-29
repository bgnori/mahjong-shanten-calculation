module

public import Shanten.Core
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Shanten

open MahjongDomain

inductive Shape
  | mentsuHand
  | sevenPairs
  | thirteenOrphans
  deriving DecidableEq

/-- The two special shapes are applicable only when the hand has no fixed melds. -/
def Applicable (shape : Shape) (hand : Hand) : Prop :=
  match shape with
  | .mentsuHand => True
  | .sevenPairs | .thirteenOrphans => hand.fixedMelds = 0

/-- Every normalized tile kind occurs at most four times. -/
def Complete : Shape → Hand → Prop
  | .mentsuHand, hand =>
      ValidCounts hand ∧
        ∃ pair melds,
          melds.length + hand.fixedMelds = 4 ∧
          HasTiles hand (pairTiles pair + MentsuCandidateList.tiles melds)
  | .sevenPairs, hand =>
      ValidCounts hand ∧
        hand.fixedMelds = 0 ∧ TileCounts.IsSevenPairs hand.counts
  | .thirteenOrphans, hand =>
      ValidCounts hand ∧
        hand.fixedMelds = 0 ∧ TileCounts.IsThirteenOrphans hand.counts

theorem complete_sevenPairs_iff_core (hand : Hand) :
    Complete .sevenPairs hand ↔
      ValidCounts hand ∧ hand.fixedMelds = 0 ∧
        TileCounts.IsSevenPairs hand.counts := by
  rfl

theorem complete_thirteenOrphans_iff_core (hand : Hand) :
    Complete .thirteenOrphans hand ↔
      ValidCounts hand ∧ hand.fixedMelds = 0 ∧
        TileCounts.IsThirteenOrphans hand.counts := by
  rfl

theorem mentsuHandCompletion_iff_shantenParts
    (counts : TileCounts) (fixedMelds : Nat) (hfixed : fixedMelds ≤ 4) :
    MentsuHandCompletion (4 - fixedMelds) counts ↔
      ∃ pair : Tile, ∃ melds : List MentsuCandidate,
        melds.length + fixedMelds = 4 ∧
          ∀ tile, counts tile = (pairTiles pair + MentsuCandidateList.tiles melds).count tile := by
  rw [mentsuHandCompletion_iff_parts]
  constructor
  · rintro ⟨⟨pair⟩, melds, hlength, hcounts⟩
    refine ⟨pair, melds, by omega, ?_⟩
    intro tile
    have h := congrFun hcounts tile
    simpa [pairTiles, MentsuCandidateList.counts,
      Multiset.count_add] using h.symm
  · rintro ⟨pair, melds, hlength, hcounts⟩
    refine ⟨⟨pair⟩, melds, by omega, ?_⟩
    funext tile
    have h := hcounts tile
    simpa [pairTiles, MentsuCandidateList.counts,
      Multiset.count_add] using h.symm

theorem mentsuComplete_iff_mentsuHandCompletion (hand : Hand) :
    Complete .mentsuHand hand ↔
      ValidCounts hand ∧
        hand.fixedMelds ≤ 4 ∧
        MahjongDomain.MentsuHandCompletion (4 - hand.fixedMelds)
          hand.counts := by
  constructor
  · rintro ⟨hvalid, pair, melds, hlength, htiles⟩
    have hfixed : hand.fixedMelds ≤ 4 := by omega
    refine ⟨hvalid, hfixed, ?_⟩
    exact (mentsuHandCompletion_iff_shantenParts
      hand.counts hand.fixedMelds hfixed).mpr ⟨pair, melds, by omega, htiles⟩
  · rintro ⟨hvalid, hfixed, hcompletion⟩
    obtain ⟨pair, melds, hlength, htiles⟩ :=
      (mentsuHandCompletion_iff_shantenParts
        hand.counts hand.fixedMelds hfixed).mp hcompletion
    exact ⟨hvalid, pair, melds, by omega, htiles⟩

lemma Complete.validCounts (hcomplete : Complete shape hand) : ValidCounts hand := by
  cases shape <;> exact hcomplete.1

/--
One improvement step either draws one tile or exchanges one standing tile for
a different kind. Both branches require valid resulting counts, and the number
of fixed melds is unchanged.
-/
def HandStep (before after : Hand) : Prop :=
  before.fixedMelds = after.fixedMelds ∧
    ((∃ drawn, ValidCounts after ∧ ∀ tile,
          after.counts tile =
            before.counts tile + (if tile = drawn then 1 else 0)) ∨
      (∃ discarded drawn, discarded ≠ drawn ∧ before.counts discarded > 0 ∧
          ValidCounts after ∧
          ∀ tile,
            after.counts tile + (if tile = discarded then 1 else 0) =
              before.counts tile + (if tile = drawn then 1 else 0)))

lemma HandStep.validCounts (hstep : HandStep before after) : ValidCounts after := by
  rcases hstep.2 with ⟨_, hvalid, _⟩ | ⟨_, _, _, _, hvalid, _⟩
  · exact hvalid
  · exact hvalid

/-- Reaching a complete hand in exactly `distance` improvement steps. -/
inductive ReachesCompletion (complete : Shape → Hand → Prop) (shape : Shape) :
    Hand → Nat → Prop
  | done {hand} : complete shape hand → ReachesCompletion complete shape hand 0
  | step {hand next distance} :
      HandStep hand next →
      ReachesCompletion complete shape next distance →
      ReachesCompletion complete shape hand (distance + 1)

/--
`value` is the shanten number for `shape` when it is the least improvement
distance to a completion, minus one. Thus distance zero is `-1` (complete)
and distance one is `0` (tenpai).

`complete` is a structural predicate for the selected winning shape. It must
describe the intended complete hands; it is deliberately not implemented by a
search or calculator here.
-/
def IsShapeShanten (hand : Hand) (shape : Shape) (value : Int) : Prop :=
  Applicable shape hand ∧
    ∃ distance : Nat,
      (distance : Int) = value + 1 ∧
      ReachesCompletion Complete shape hand distance ∧
      ∀ smaller : Nat, smaller < distance →
        ¬ ReachesCompletion Complete shape hand smaller

/--
There is at most one shanten value for a given hand shape.
-/
theorem isShapeShanten_unique
    (h₁ : IsShapeShanten hand shape value₁)
    (h₂ : IsShapeShanten hand shape value₂) :
    value₁ = value₂ := by
  rcases h₁ with ⟨_, distance₁, hvalue₁, hreaches₁, hminimal₁⟩
  rcases h₂ with ⟨_, distance₂, hvalue₂, hreaches₂, hminimal₂⟩
  have hdistance : distance₁ = distance₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h₁₂ | h₂₁
    · exact hminimal₂ distance₁ h₁₂ hreaches₁
    · exact hminimal₁ distance₂ h₂₁ hreaches₂
  omega

/-- Any completion path bounds the minimal completion distance. -/
lemma IsShapeShanten.add_one_le_of_reachesCompletion
    (hvalue : IsShapeShanten hand shape value)
    (hreach : ReachesCompletion Complete shape hand distance) :
    value + 1 ≤ (distance : Int) := by
  obtain ⟨_, minimum, hminimum, _, hminimal⟩ := hvalue
  have : minimum ≤ distance := by
    by_contra h
    exact hminimal distance (by omega) hreach
  omega

lemma IsShapeShanten.le_of_completion_bound
    (hvalue : IsShapeShanten hand shape value)
    (hbound : ∃ distance : Nat, distance ≤ bound ∧
      ReachesCompletion Complete shape hand distance) :
    value ≤ (bound : Int) - 1 := by
  obtain ⟨distance, hbound, hreach⟩ := hbound
  have := hvalue.add_one_le_of_reachesCompletion hreach
  omega

/-- An applicable reachable shape has a shanten value bounded by the given path. -/
theorem exists_isShapeShanten_of_reachesCompletion
    (hreach : ReachesCompletion Complete shape hand distance)
    (happlicable : Applicable shape hand) :
    ∃ value : Int, IsShapeShanten hand shape value ∧
      value ≤ (distance : Int) - 1 := by
  classical
  have hexists : ∃ distance, ReachesCompletion Complete shape hand distance :=
    ⟨distance, hreach⟩
  have hvalue : IsShapeShanten hand shape ((Nat.find hexists : Int) - 1) :=
    ⟨happlicable, Nat.find hexists, by omega, Nat.find_spec hexists,
      fun smaller hsmaller => Nat.find_min hexists hsmaller⟩
  refine ⟨_, hvalue, ?_⟩
  have := hvalue.add_one_le_of_reachesCompletion hreach
  omega

/- A missing value means that the shape is not a candidate for this hand. -/
noncomputable def ShapeShanten (hand : Hand) (shape : Shape) : Option Int :=
  by
    classical
    exact if h : ∃ value : Int, IsShapeShanten hand shape value then
      some (Classical.choose h)
    else
      none

theorem shapeShanten_eq_some_iff :
    ShapeShanten hand shape = some value ↔
      IsShapeShanten hand shape value := by
  classical
  unfold ShapeShanten
  split
  next h =>
    constructor
    · intro heq
      have hvalue : Classical.choose h = value := Option.some.inj heq
      exact hvalue ▸ Classical.choose_spec h
    · intro hvalue
      exact congrArg some (isShapeShanten_unique (Classical.choose_spec h) hvalue)
  next h =>
    constructor
    · simp
    · intro hvalue
      exact False.elim (h ⟨value, hvalue⟩)

def minOption : Option Int → Option Int → Option Int
  | none, other => other
  | other, none => other
  | some value₁, some value₂ => some (min value₁ value₂)

/--
The overall shanten value is the least value among the shapes that have a
finite value. Shapes with no value are omitted from the minimum.
-/
noncomputable def OverallShanten (hand : Hand) : Option Int :=
  minOption
    (ShapeShanten hand .mentsuHand)
    (minOption
      (ShapeShanten hand .sevenPairs)
      (ShapeShanten hand .thirteenOrphans))

/--
Relational characterization of `OverallShanten`. This is retained for proofs
that reason about a particular finite value rather than the `Option` API.
-/
def IsOverallShanten (hand : Hand) (value : Int) : Prop :=
  OverallShanten hand = some value


end Shanten
