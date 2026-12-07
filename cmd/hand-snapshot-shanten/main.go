package main

import (
	"encoding/json"
	"fmt"
	"io"
	"os"

	shanten "github.com/bgnori/mahjong-shanten-calculation"
)

type snapshotRequest struct {
	StandingTile37Codes []int `json:"standing_tile37_codes"`
	FixedMelds          []struct {
		CallKind    string `json:"call_kind"`
		Tile37Codes []int  `json:"tile37_codes"`
	} `json:"fixed_melds"`
}

type inputPayload struct {
	Snapshots []snapshotRequest `json:"snapshots"`
}

type snapshotResult struct {
	MentsuHandShanten         int  `json:"mentsu_hand_shanten"`
	SevenPairsApplicable      bool `json:"seven_pairs_applicable"`
	SevenPairsShanten         *int `json:"seven_pairs_shanten"`
	ThirteenOrphansApplicable bool `json:"thirteen_orphans_applicable"`
	ThirteenOrphansShanten    *int `json:"thirteen_orphans_shanten"`
}

func makeInput(request snapshotRequest) (shanten.Input, error) {
	var input shanten.Input
	for _, code := range request.StandingTile37Codes {
		if code < 0 || code >= len(input.Standing) {
			return input, fmt.Errorf("standing tile37 code %d is outside 0..36", code)
		}
		input.Standing[code]++
	}
	for meldIndex, requestMeld := range request.FixedMelds {
		meld := shanten.Meld{}
		switch requestMeld.CallKind {
		case "chi":
			meld.Kind = shanten.Chi
		case "pon":
			meld.Kind = shanten.Pon
		case "closed_kan":
			meld.Kind = shanten.Ankan
		case "open_kan":
			meld.Kind = shanten.Daiminkan
		case "added_kan":
			meld.Kind = shanten.Kakan
		default:
			return input, fmt.Errorf("fixed_melds[%d] has unsupported kind %q", meldIndex, requestMeld.CallKind)
		}
		for _, code := range requestMeld.Tile37Codes {
			if code < 0 || code >= len(meld.Tiles) {
				return input, fmt.Errorf("fixed_melds[%d] tile37 code %d is outside 0..36", meldIndex, code)
			}
			meld.Tiles[code]++
		}
		input.Melds = append(input.Melds, meld)
	}
	return input, nil
}

func run(reader io.Reader, writer io.Writer) error {
	var payload inputPayload
	if err := json.NewDecoder(reader).Decode(&payload); err != nil {
		return fmt.Errorf("parse input JSON: %w", err)
	}

	results := make([]snapshotResult, 0, len(payload.Snapshots))
	calculator := shanten.CapacityCalculator{}
	for index, request := range payload.Snapshots {
		input, err := makeInput(request)
		if err != nil {
			return fmt.Errorf("snapshots[%d]: %w", index, err)
		}
		result, err := calculator.Calculate(input)
		if err != nil {
			return fmt.Errorf("snapshots[%d]: %w", index, err)
		}
		row := snapshotResult{MentsuHandShanten: result.MentsuHand}
		if result.SevenPairs.Applicable {
			value := result.SevenPairs.Shanten
			row.SevenPairsApplicable = true
			row.SevenPairsShanten = &value
		}
		if result.ThirteenOrphans.Applicable {
			value := result.ThirteenOrphans.Shanten
			row.ThirteenOrphansApplicable = true
			row.ThirteenOrphansShanten = &value
		}
		results = append(results, row)
	}

	output := struct {
		ContractVersion string           `json:"contract_version"`
		Snapshots       []snapshotResult `json:"snapshots"`
	}{
		ContractVersion: shanten.ContractVersion,
		Snapshots:       results,
	}
	encoder := json.NewEncoder(writer)
	if err := encoder.Encode(output); err != nil {
		return fmt.Errorf("write output JSON: %w", err)
	}
	return nil
}

func main() {
	if err := run(os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
