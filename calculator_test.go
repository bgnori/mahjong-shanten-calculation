package shanten

import (
	"errors"
	"testing"
)

func testCounts37(tiles ...int) Counts37 {
	var counts Counts37
	for _, tile := range tiles {
		counts[tile]++
	}
	return counts
}

func TestCapacityCalculatorCompleteMentsuHand(t *testing.T) {
	input := Input{Standing: testCounts37(
		1, 1, 1, 2, 3, 4,
		15, 16, 17,
		27, 28, 29,
		30, 30,
	)}

	result, err := (CapacityCalculator{}).Calculate(input)
	if err != nil {
		t.Fatal(err)
	}
	if result.MentsuHand != -1 || result.Shanten != -1 {
		t.Fatalf("complete mentsu hand result = %+v, want -1", result)
	}
	if !result.SevenPairs.Applicable || !result.ThirteenOrphans.Applicable {
		t.Fatalf("special shapes should be applicable without melds: %+v", result)
	}
}

func TestCapacityCalculatorSpecialShapeCompletion(t *testing.T) {
	t.Run("seven pairs", func(t *testing.T) {
		var standing Counts37
		for tile := 1; tile <= 7; tile++ {
			standing[tile] = 2
		}
		result, err := (CapacityCalculator{}).Calculate(Input{Standing: standing})
		if err != nil {
			t.Fatal(err)
		}
		if result.SevenPairs.Shanten != -1 || result.Shanten != -1 {
			t.Fatalf("seven-pairs result = %+v, want -1", result)
		}
	})

	t.Run("thirteen orphans", func(t *testing.T) {
		standing := testCounts37(1, 9, 11, 19, 21, 29, 30, 30, 31, 32, 33, 34, 35, 36)
		result, err := (CapacityCalculator{}).Calculate(Input{Standing: standing})
		if err != nil {
			t.Fatal(err)
		}
		if result.ThirteenOrphans.Shanten != -1 || result.Shanten != -1 {
			t.Fatalf("thirteen-orphans result = %+v, want -1", result)
		}
	})
}

func TestCapacityCalculatorKanOccupancy(t *testing.T) {
	input := Input{
		Standing: testCounts37(
			2, 3, 4,
			15, 16, 17,
			27, 28, 29,
			30, 30,
		),
		Melds: []Meld{{
			Kind:  Ankan,
			Tiles: testCounts37(1, 1, 1, 1),
		}},
	}

	result, err := (CapacityCalculator{}).Calculate(input)
	if err != nil {
		t.Fatal(err)
	}
	if result.MentsuHand != -1 || result.Shanten != -1 {
		t.Fatalf("kan-complete result = %+v, want -1", result)
	}
	if result.SevenPairs.Applicable || result.ThirteenOrphans.Applicable {
		t.Fatalf("special shapes must be inapplicable with ankan: %+v", result)
	}
}

func TestCapacityCalculatorRejectsCombinedPhysicalCapacity(t *testing.T) {
	input := Input{
		Standing: testCounts37(0, 5, 5),
		Melds: []Meld{{
			Kind:  Pon,
			Tiles: testCounts37(5, 5, 5),
		}},
	}
	_, err := (CapacityCalculator{}).Calculate(input)
	if !errors.Is(err, ErrInvalidCount) {
		t.Fatalf("error = %v, want ErrInvalidCount", err)
	}
}

func TestCapacityCalculatorRejectsInvalidChi(t *testing.T) {
	input := Input{
		Standing: testCounts37(1, 1, 1, 2, 3, 4, 15, 16, 17, 27, 28, 29, 30, 30),
		Melds: []Meld{{
			Kind:  Chi,
			Tiles: testCounts37(1, 2, 4),
		}},
	}
	_, err := (CapacityCalculator{}).Calculate(input)
	if !errors.Is(err, ErrInvalidMeld) {
		t.Fatalf("error = %v, want ErrInvalidMeld", err)
	}
}

func BenchmarkCapacityCalculatorCalculate(b *testing.B) {
	input := Input{Standing: testCounts37(
		1, 1, 1, 2, 3, 4,
		15, 16, 17,
		27, 28, 29,
		30, 30,
	)}
	calculator := CapacityCalculator{}
	b.ResetTimer()
	for range b.N {
		if _, err := calculator.Calculate(input); err != nil {
			b.Fatal(err)
		}
	}
}
