module

public import MahjongDomain.Representation
public import MahjongDomain.Tile37
public import Shanten.Capacity.Basic

@[expose] public section

/-!
# Signed aka37 inputs and normalization

Indices 0/10/20 are red fives; 1..9/11..19/21..29 are ordinary
suited tiles; 30..36 are honors. Normalization is linear over integers.
-/

namespace Shanten.Input37

open MahjongDomain

structure MeldInput where
  kind : String
  tiles : Tile37SignedCounts

structure Input where
  standing : Tile37SignedCounts
  melds : List MeldInput

def meldCounts : List MeldInput → Tile37SignedCounts
  | [] => fun _ => 0
  | meld :: rest => fun identity => meld.tiles identity + meldCounts rest identity

def totalCounts (input : Input) : Tile37SignedCounts :=
  fun identity => input.standing identity + meldCounts input.melds identity

def standingCount (input : Input) : Int :=
  ∑ identity, input.standing identity

def Nonnegative (counts : Tile37SignedCounts) : Prop :=
  ∀ index : Fin 37, 0 ≤ counts (Tile37.ofIndex index)

instance (counts : Tile37SignedCounts) : Decidable (Nonnegative counts) :=
  Fintype.decidableForallFintype

lemma normalizeTile37SignedCounts_nonneg (h : Nonnegative counts) (tile : Tile) :
    0 ≤ normalizeTile37SignedCounts counts tile := by
  unfold normalizeTile37SignedCounts
  apply Finset.sum_nonneg
  intro index _
  split
  · have hindex := h index.index
    rw [Tile37.ofIndex_index] at hindex
    exact hindex
  · omega

def kindMatches (kind : String) : Capacity.FixedMeld → Bool
  | .meld (.shuntsu _) => kind == "chi"
  | .meld (.koutsu _) => kind == "pon"
  | .kan _ => kind == "ankan" || kind == "daiminkan" || kind == "kakan"

def MatchesMeld (raw : MeldInput) (target : Capacity.FixedMeld) : Prop :=
  kindMatches raw.kind target = true ∧
    ∀ tile, normalizeTile37SignedCounts raw.tiles tile =
      (target.tiles.count tile : Int)

instance (raw : MeldInput) (target : Capacity.FixedMeld) :
    Decidable (MatchesMeld raw target) :=
  @instDecidableAnd _ _ inferInstance Fintype.decidableForallFintype

def Valid (input : Input) : Prop :=
  Nonnegative input.standing ∧
    (∀ index : Fin input.melds.length, Nonnegative input.melds[index].tiles) ∧
    (∀ index : Fin 37, totalCounts input (Tile37.ofIndex index) ≤
      ((Tile37.ofIndex index).capacity : Int)) ∧
    input.melds.length ≤ 4 ∧
    (standingCount input + 3 * (input.melds.length : Int) = 13 ∨
      standingCount input + 3 * (input.melds.length : Int) = 14) ∧
    ∀ index : Fin input.melds.length, ∃ target, MatchesMeld input.melds[index] target

end Shanten.Input37
