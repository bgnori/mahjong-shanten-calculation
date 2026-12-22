module

public import Shanten.MentsuHand
public import Shanten.ThirteenOrphans
public import Shanten.Bounds
public import Shanten.Capacity
public import Shanten.Input37
public import Shanten.Experimental.SuitDP.Global
public import Mathlib.Util.AssertNoSorry

@[expose] public section

/-!
# Proof checks

Reject transitive `sorryAx` dependencies in the main exit theorems.
Existing `native_decide` dependencies are permitted.
-/

namespace Shanten

open MahjongDomain

/-- The seven-pairs completion condition before the Core migration
(`290f1ee` parent), for every hand including invalid inputs. -/
theorem legacy_sevenPairs_complete_iff (hand : Hand) :
    (ValidCounts hand ∧ hand.fixedMelds = 0 ∧
      ∃ pairs : Finset Tile, pairs.card = 7 ∧
        HasTiles hand
          (pairs.toList.foldr (fun tile rest => pairTiles tile + rest) 0)) ↔
      Complete .sevenPairs hand := by
  constructor
  · rintro ⟨valid, fixed, pairs, card, tiles⟩
    refine ⟨valid, fixed, ?_, ?_⟩
    · intro tile
      rw [tiles tile, multiset_count_fold_pairTiles]
      split <;> simp
    · have eq : Finset.univ.filter (fun tile => hand.counts tile = 2) = pairs := by
        ext tile
        simp [tiles tile, multiset_count_fold_pairTiles]
      rw [eq, card]
  · rintro ⟨valid, fixed, shape⟩
    let pairs := Finset.univ.filter (fun tile => hand.counts tile = 2)
    refine ⟨valid, fixed, pairs, shape.2, ?_⟩
    intro tile
    rw [multiset_count_fold_pairTiles]
    by_cases mem : tile ∈ pairs
    · have count : hand.counts tile = 2 := (Finset.mem_filter.mp mem).2
      simp [mem, count]
    · have count : hand.counts tile = 0 := by
        rcases shape.1 tile with zero | two
        · exact zero
        · exact False.elim (mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, two⟩))
      simp [mem, count]

/-- The thirteen-orphans completion condition before the Core migration
(`290f1ee` parent). -/
theorem legacy_thirteenOrphans_complete_iff (hand : Hand) :
    (ValidCounts hand ∧ hand.fixedMelds = 0 ∧
      ∃ pair, pair ∈ orphanKinds ∧
        HasTiles hand (orphanTiles + Multiset.replicate 1 pair)) ↔
      Complete .thirteenOrphans hand := by
  rfl

assert_no_sorry legacy_sevenPairs_complete_iff
assert_no_sorry legacy_thirteenOrphans_complete_iff

assert_no_sorry HandStep.validCounts
assert_no_sorry ReachesHand.validCounts
assert_no_sorry ReachesCompletion.exists_reachesHand
assert_no_sorry ReachesCompletion.exists_valid_completion
assert_no_sorry exchangeHand_step
assert_no_sorry reachesHand_targetHand_of_equal_sum
assert_no_sorry reachesCompletion_of_one_more_target_tile
assert_no_sorry generalMentsuHandMinimumSearch_eq_some_iff
assert_no_sorry generalMentsuHandMinimumSearch_exists_unique
assert_no_sorry generalMentsuHandMinimumSearch_optimal
assert_no_sorry MentsuHandBlockDecomposition.exists_tileBatchScan_complete
assert_no_sorry reaches_sevenPairs_completion
assert_no_sorry overallShanten_le_six_of_thirteenTileHand
assert_no_sorry thirteenOrphansShanten_maximum
assert_no_sorry Capacity.ValidHand.validCounts
assert_no_sorry Capacity.ValidHand.exchange
assert_no_sorry Capacity.ReachesHand.validHand
assert_no_sorry Capacity.ReachesCompletion.toAbstract
assert_no_sorry Capacity.isShapeShanten_unique
assert_no_sorry Capacity.IsShapeShanten.abstract_le
assert_no_sorry Capacity.isShapeShanten_nil_iff
assert_no_sorry Capacity.Examples.inputA_shanten
assert_no_sorry Capacity.Examples.inputB_shanten
assert_no_sorry Capacity.reachesCompletion_of_one_more_target_tile
assert_no_sorry Capacity.mem_generalMentsuHandStates_iff
assert_no_sorry Capacity.generalMentsuHandMinimumSearch_eq_some_iff
assert_no_sorry Capacity.generalMentsuHandMinimumSearch_exists_unique
assert_no_sorry Capacity.generalMentsuHandMinimumSearch_optimal
assert_no_sorry Capacity.generalMentsuHandMinimumSearch_nil
assert_no_sorry Capacity.Examples.inputA_search
assert_no_sorry Capacity.Examples.inputB_search
assert_no_sorry Capacity.generalMentsuHandMinimumSearch_eq_some_iff_of_fourteen
assert_no_sorry Capacity.generalMentsuHandMinimumSearch_exists_unique_of_fourteen
assert_no_sorry Capacity.generalMentsuHandMinimumSearch_optimal_of_fourteen
assert_no_sorry Capacity.generalMentsuHandMinimumSearch_eq_neg_one_iff
assert_no_sorry Capacity.generalMentsuHandMinimumSearch_eq_minimumDiscardSearch
assert_no_sorry Capacity.mem_optimalDiscards_iff
assert_no_sorry Capacity.optimalDiscards_nonempty
assert_no_sorry Capacity.Examples.fourteenA_search
assert_no_sorry Capacity.Examples.fourteenB_search
assert_no_sorry Capacity.Examples.fourteenComplete_search
assert_no_sorry Capacity.Examples.fourteenBlocked_search
assert_no_sorry sevenPairsShanten_isShapeShanten
assert_no_sorry kokushiShanten_isShapeShanten
assert_no_sorry Capacity.sevenPairsSearch_eq_some_iff
assert_no_sorry Capacity.thirteenOrphansSearch_eq_some_iff
assert_no_sorry Capacity.sevenPairsSearch_eq_none_iff
assert_no_sorry Capacity.thirteenOrphansSearch_eq_none_iff
assert_no_sorry Capacity.Examples.sevenPairsFormula_search
assert_no_sorry Capacity.Examples.sevenPairsQuads_search
assert_no_sorry Capacity.Examples.kokushiFormula_search
assert_no_sorry Capacity.Examples.kokushiNonOrphanPair_search
assert_no_sorry Capacity.isOverallShanten_unique
assert_no_sorry Capacity.isOverallShanten_neg_one_iff
assert_no_sorry Capacity.shapeSearch_eq_some_iff
assert_no_sorry Capacity.shapeSearch_eq_none_iff
assert_no_sorry Capacity.overallMinimumSearch_eq_some_iff
assert_no_sorry Capacity.overallMinimumSearch_exists_unique
assert_no_sorry Capacity.overallMinimumSearch_of_fixed
assert_no_sorry Capacity.overallMinimumSearch_neg_one_le
assert_no_sorry Capacity.overallMinimumSearch_eq_neg_one_iff
assert_no_sorry Capacity.overallMinimumSearch_nil
assert_no_sorry Capacity.Examples.overallFixed_search
assert_no_sorry Capacity.Examples.overallMentsuComplete_search
assert_no_sorry Capacity.Examples.overallSevenPairsAndThirteenOrphansComplete_search
assert_no_sorry MahjongDomain.normalizeTile37SignedCounts_add
assert_no_sorry MahjongDomain.normalizeTile37SignedCounts_total
assert_no_sorry MahjongDomain.normalizeTile37SignedCounts_capacity
assert_no_sorry MahjongDomain.normalizeTile37SignedCounts_le_four
assert_no_sorry Input37.normalizeTile37SignedCounts_nonneg
assert_no_sorry Input37.parseMeld_some_matches
assert_no_sorry Input37.parseMeld_isSome_iff
assert_no_sorry Input37.validateAndNormalize_accepts_iff
assert_no_sorry Input37.normalizedHand_tileCount
assert_no_sorry Input37.parsedMelds_counts
assert_no_sorry Input37.validateAndNormalize_valid
assert_no_sorry Input37.validated_overall_eq_some_iff
assert_no_sorry Input37.validated_overall_exists_unique
assert_no_sorry Input37.normalized_equivalent
assert_no_sorry Input37.overall_normalization_invariant
assert_no_sorry Input37.Examples.red_mixture_normalizes
assert_no_sorry Input37.Examples.fourteen_normalizes
assert_no_sorry Input37.Examples.melds_normalize
assert_no_sorry Input37.Examples.physical_capacity_rejections
assert_no_sorry Input37.Examples.negative_count_rejections
assert_no_sorry Input37.Examples.malformed_meld_rejections
assert_no_sorry Input37.Examples.hand_size_rejections
assert_no_sorry Input37.Examples.red_identity_invariant
assert_no_sorry MahjongDomain.Pair.counts_eq_pair_add_remaining
assert_no_sorry MahjongDomain.MentsuCandidate.tiles_card
assert_no_sorry mentsuHandCompletion_iff_shantenParts
assert_no_sorry mentsuComplete_iff_mentsuHandCompletion
assert_no_sorry complete_sevenPairs_iff_core
assert_no_sorry complete_thirteenOrphans_iff_core
assert_no_sorry Capacity.Complete.mentsuHand_iff_mentsuHandCompletion
assert_no_sorry Capacity.isShapeShanten_zero_iff_exists_fixedContextWait
assert_no_sorry Capacity.complete_mentsuHand_iff_of_four_fixed
assert_no_sorry Input37.normalizedHand_counts_cast
assert_no_sorry Input37.validateAndNormalize_valid
assert_no_sorry Experimental.SuitDP.stateIndex_lt_250
assert_no_sorry Experimental.SuitDP.stateIndex_injective
assert_no_sorry Experimental.SuitDP.minInsert_away
assert_no_sorry Experimental.SuitDP.choice_legal_iff
assert_no_sorry Experimental.SuitDP.Choice.nextKey_bounds
assert_no_sorry Experimental.SuitDP.minInsert_preserves_minimum
assert_no_sorry Experimental.SuitDP.incomingCosts_minimum_iff
assert_no_sorry Experimental.SuitDP.advance_represents
assert_no_sorry Experimental.SuitDP.scanFrontier_represents
assert_no_sorry Experimental.SuitDP.Frontier.initial_represents
assert_no_sorry Experimental.SuitDP.scanCosts_minimum
assert_no_sorry Experimental.SuitDP.scanReachable_iff_localTarget
assert_no_sorry Experimental.SuitDP.localCosts_positional_minimum
assert_no_sorry Experimental.SuitDP.LocalTarget.materialize
assert_no_sorry Experimental.SuitDP.LocalTarget.toCoreDecomposition
assert_no_sorry Experimental.SuitDP.LocalTarget.toCoreOfRegion
assert_no_sorry Experimental.SuitDP.LocalTarget.ofCoreOfRegion
assert_no_sorry Experimental.SuitDP.localCosts_core_minimum
assert_no_sorry Experimental.SuitDP.combine_minimum
assert_no_sorry Experimental.SuitDP.minimumSearch_core_regions
assert_no_sorry Experimental.SuitDP.coreRegionsCosts_iff_coreCompletionCosts
assert_no_sorry Experimental.SuitDP.minimumSearch_eq_capacity_search
assert_no_sorry Experimental.CachedSuitDP.Cache.empty_sound
assert_no_sorry Experimental.CachedSuitDP.minimumSearch_eq_capacity_search
assert_no_sorry SnapshotSearch.evaluate_eq_shapeSearch
assert_no_sorry SnapshotSearch.Values.eq_of_satisfiesSpec
assert_no_sorry SnapshotSearch.evaluate_snapshot_satisfiesSpec
assert_no_sorry Experimental.SuitDP.shuntsuTiles_eq_rankTiles
assert_no_sorry Experimental.SuitDP.shuntsuCandidates_tiles
assert_no_sorry Experimental.SuitDP.shuntsuCarry_step
assert_no_sorry Experimental.SuitDP.localChoice_coreStep
assert_no_sorry Experimental.SuitDP.carryTiles_card_of_twoRanks
assert_no_sorry Experimental.SuitDP.LocalTarget.nil_indices
assert_no_sorry Experimental.SuitDP.LocalTarget.singleton_previous_eq_zero
assert_no_sorry Experimental.SuitDP.carryTiles_singleton_eq_older
assert_no_sorry Experimental.SuitDP.carryTiles_card_of_localTarget

end Shanten
