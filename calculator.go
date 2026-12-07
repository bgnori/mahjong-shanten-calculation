package shanten

import (
	"fmt"
	"math"
)

// CapacityCalculator computes shanten values using the physical-copy limits
// retained by fixed melds.
type CapacityCalculator struct{}

func (CapacityCalculator) Calculate(input Input) (Result, error) {
	if len(input.Melds) > 4 {
		return Result{}, fmt.Errorf("%w: meld count %d exceeds four", ErrInvalidHand, len(input.Melds))
	}

	var standing [34]int
	var fixed [34]int
	var occupied37 Counts37
	standingTotal := 0
	for index, count := range input.Standing {
		if count < 0 || count > tile37Capacity(index) {
			return Result{}, fmt.Errorf("%w: standing tile37[%d]=%d", ErrInvalidCount, index, count)
		}
		occupied37[index] = count
		standingTotal += count
		normalized := normalizedTileIndex(index)
		standing[normalized] += count
	}

	for meldIndex, meld := range input.Melds {
		meldCounts, err := validateMeld(meld)
		if err != nil {
			return Result{}, fmt.Errorf("meld[%d]: %w", meldIndex, err)
		}
		for index, count := range meld.Tiles {
			if count < 0 || count > tile37Capacity(index) {
				return Result{}, fmt.Errorf("%w: meld[%d].tile37[%d]=%d", ErrInvalidCount, meldIndex, index, count)
			}
			occupied37[index] += count
			if occupied37[index] > tile37Capacity(index) {
				return Result{}, fmt.Errorf("%w: tile37[%d] occupied count %d", ErrInvalidCount, index, occupied37[index])
			}
			fixed[normalizedTileIndex(index)] += count
		}
		for index, count := range meldCounts {
			if count != 0 && fixed[index] > 4 {
				return Result{}, fmt.Errorf("%w: normalized tile[%d] fixed count %d", ErrInvalidCount, index, fixed[index])
			}
		}
	}
	for index := range standing {
		if standing[index]+fixed[index] > 4 {
			return Result{}, fmt.Errorf(
				"%w: normalized tile[%d] occupied count %d",
				ErrInvalidCount,
				index,
				standing[index]+fixed[index],
			)
		}
	}

	equivalentSize := standingTotal + 3*len(input.Melds)
	if equivalentSize != 13 && equivalentSize != 14 {
		return Result{}, fmt.Errorf("%w: standing total %d plus fixed melds is not 13- or 14-tile equivalent", ErrInvalidHand, standingTotal)
	}
	for index, count := range occupied37 {
		if count > tile37Capacity(index) {
			return Result{}, fmt.Errorf("%w: tile37[%d] occupied count %d", ErrInvalidCount, index, count)
		}
	}

	mentsu, err := mentsuShanten(standing, fixed, len(input.Melds))
	if err != nil {
		return Result{}, err
	}
	result := Result{
		MentsuHand:      mentsu,
		SevenPairs:      ShapeResult{},
		ThirteenOrphans: ShapeResult{},
		Shanten:         mentsu,
	}
	if len(input.Melds) == 0 {
		result.SevenPairs = ShapeResult{Shanten: sevenPairsShanten(standing), Applicable: true}
		result.ThirteenOrphans = ShapeResult{Shanten: thirteenOrphansShanten(standing), Applicable: true}
		result.Shanten = min(result.Shanten, result.SevenPairs.Shanten, result.ThirteenOrphans.Shanten)
	}
	return result, nil
}

func tile37Capacity(index int) int {
	switch index {
	case 0, 10, 20:
		return 1
	case 5, 15, 25:
		return 3
	default:
		return 4
	}
}

func normalizedTileIndex(index int) int {
	switch {
	case index == 0:
		return 4
	case index <= 9:
		return index - 1
	case index == 10:
		return 13
	case index <= 19:
		return index - 2
	case index == 20:
		return 22
	case index <= 29:
		return index - 3
	default:
		return index - 3
	}
}

func validateMeld(meld Meld) ([34]int, error) {
	var normalized [34]int
	total := 0
	for index, count := range meld.Tiles {
		if count < 0 || count > tile37Capacity(index) {
			return normalized, fmt.Errorf("%w: tile37[%d]=%d", ErrInvalidCount, index, count)
		}
		total += count
		normalized[normalizedTileIndex(index)] += count
	}

	switch meld.Kind {
	case Chi:
		if total != 3 {
			return normalized, fmt.Errorf("%w: chi must contain three tiles", ErrInvalidMeld)
		}
		first := -1
		for index, count := range normalized {
			if count == 0 {
				continue
			}
			if count != 1 {
				return normalized, fmt.Errorf("%w: chi has a repeated tile kind", ErrInvalidMeld)
			}
			if first < 0 {
				first = index
			}
		}
		if first < 0 || first >= 27 || first%9 > 6 ||
			normalized[first+1] != 1 || normalized[first+2] != 1 {
			return normalized, fmt.Errorf("%w: chi is not three consecutive suited tiles", ErrInvalidMeld)
		}
	case Pon, Ankan, Daiminkan, Kakan:
		expected := 3
		if meld.Kind != Pon {
			expected = 4
		}
		if total != expected {
			return normalized, fmt.Errorf("%w: %s must contain %d tiles", ErrInvalidMeld, meld.Kind, expected)
		}
		found := false
		for _, count := range normalized {
			if count == 0 {
				continue
			}
			if found || count != expected {
				return normalized, fmt.Errorf("%w: %s must contain one tile kind", ErrInvalidMeld, meld.Kind)
			}
			found = true
		}
	default:
		return normalized, fmt.Errorf("%w: unknown kind %q", ErrInvalidMeld, meld.Kind)
	}
	return normalized, nil
}

type localSearchState struct {
	remaining uint32
	index     uint8
	melds     uint8
	pair      uint8
}

func localMinimumCosts(
	hand, fixed [34]int,
	start, size, maxMelds int,
	suited bool,
) [5][2]int {
	const infinity = math.MaxInt / 4
	var capacities uint32
	for tile := 0; tile < size; tile++ {
		capacity := 4 - fixed[start+tile]
		capacities |= uint32(capacity) << (3 * tile)
	}

	cache := make(map[localSearchState]int)
	var solve func(index int, remaining uint32, meldsLeft, pairLeft int) int
	solve = func(index int, remaining uint32, meldsLeft, pairLeft int) int {
		if meldsLeft == 0 && pairLeft == 0 {
			return 0
		}
		if index == size {
			return infinity
		}
		state := localSearchState{
			remaining: remaining,
			index:     uint8(index),
			melds:     uint8(meldsLeft),
			pair:      uint8(pairLeft),
		}
		if result, exists := cache[state]; exists {
			return result
		}

		nextIndex := index + 1
		mask := uint32(1)<<(3*nextIndex) - 1
		best := solve(nextIndex, remaining&^mask, meldsLeft, pairLeft)
		take := func(tiles ...int) {
			nextRemaining := remaining
			cost := 0
			for _, tile := range tiles {
				shift := 3 * tile
				available := int((nextRemaining >> shift) & 7)
				used := int((capacities>>shift)&7) - available
				if used >= hand[start+tile] {
					cost++
				}
				nextRemaining -= uint32(1) << shift
			}
			candidate := cost + solve(index, nextRemaining, meldsLeft-1, pairLeft)
			if candidate < best {
				best = candidate
			}
		}

		if meldsLeft > 0 {
			available := int((remaining >> (3 * index)) & 7)
			if available >= 3 {
				take(index, index, index)
			}
			if suited && index+2 < size &&
				(remaining>>(3*(index+1)))&7 > 0 &&
				(remaining>>(3*(index+2)))&7 > 0 &&
				available > 0 {
				take(index, index+1, index+2)
			}
		}
		if pairLeft > 0 && (remaining>>(3*index))&7 >= 2 {
			nextRemaining := remaining
			cost := 0
			for range 2 {
				shift := 3 * index
				available := int((nextRemaining >> shift) & 7)
				used := int((capacities>>shift)&7) - available
				if used >= hand[start+index] {
					cost++
				}
				nextRemaining -= uint32(1) << shift
			}
			candidate := cost + solve(index, nextRemaining, meldsLeft, pairLeft-1)
			if candidate < best {
				best = candidate
			}
		}

		cache[state] = best
		return best
	}

	var result [5][2]int
	for melds := range result {
		for pair := range result[melds] {
			result[melds][pair] = infinity
			if melds <= maxMelds {
				result[melds][pair] = solve(0, capacities, melds, pair)
			}
		}
	}
	return result
}

func mentsuShanten(hand, fixed [34]int, fixedMelds int) (int, error) {
	targetMelds := 4 - fixedMelds
	type block struct {
		start  int
		size   int
		suited bool
	}
	blocks := [...]block{
		{start: 0, size: 9, suited: true},
		{start: 9, size: 9, suited: true},
		{start: 18, size: 9, suited: true},
		{start: 27, size: 7},
	}
	const infinity = math.MaxInt / 4
	dp := [5][2]int{}
	for melds := range dp {
		for pair := range dp[melds] {
			dp[melds][pair] = infinity
		}
	}
	dp[0][0] = 0

	for _, current := range blocks {
		best := localMinimumCosts(
			hand,
			fixed,
			current.start,
			current.size,
			targetMelds,
			current.suited,
		)

		next := [5][2]int{}
		for melds := range next {
			for pair := range next[melds] {
				next[melds][pair] = infinity
			}
		}
		for usedMelds := 0; usedMelds <= targetMelds; usedMelds++ {
			for usedPair := 0; usedPair <= 1; usedPair++ {
				if dp[usedMelds][usedPair] == infinity {
					continue
				}
				for blockMelds := 0; usedMelds+blockMelds <= targetMelds; blockMelds++ {
					for blockPair := 0; usedPair+blockPair <= 1; blockPair++ {
						candidate := dp[usedMelds][usedPair] + best[blockMelds][blockPair]
						if candidate < next[usedMelds+blockMelds][usedPair+blockPair] {
							next[usedMelds+blockMelds][usedPair+blockPair] = candidate
						}
					}
				}
			}
		}
		dp = next
	}
	distance := dp[targetMelds][1]
	if distance == infinity {
		return 0, fmt.Errorf("%w: no capacity-valid mentsu target", ErrInvalidHand)
	}
	return distance - 1, nil
}

func sevenPairsShanten(hand [34]int) int {
	pairs := 0
	distinct := 0
	for _, count := range hand {
		if count > 0 {
			distinct++
		}
		if count >= 2 {
			pairs++
		}
	}
	missingKinds := 7 - distinct
	if missingKinds < 0 {
		missingKinds = 0
	}
	return 6 - pairs + missingKinds
}

func thirteenOrphansShanten(hand [34]int) int {
	orphanIndices := [...]int{0, 8, 9, 17, 18, 26, 27, 28, 29, 30, 31, 32, 33}
	distinct := 0
	hasPair := false
	for _, index := range orphanIndices {
		if hand[index] > 0 {
			distinct++
		}
		if hand[index] >= 2 {
			hasPair = true
		}
	}
	result := 13 - distinct
	if hasPair {
		result--
	}
	return result
}
