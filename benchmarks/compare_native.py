#!/usr/bin/env python3
"""Compare native Lean and Go batch calculations on deterministic synthetic hands."""

import argparse
import json
import random
import subprocess
import time
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def tile37(tile_id: int) -> int:
    kind, copy = divmod(tile_id, 4)
    if kind in (4, 13, 22) and copy == 0:
        return {4: 0, 13: 10, 22: 20}[kind]
    return kind // 9 * 10 + kind % 9 + 1 if kind < 27 else kind + 3


def synthetic_requests(count: int, seed: int, fixed_melds: int | None) -> list[dict]:
    randomizer = random.Random(seed)
    requests = []
    for index in range(count):
        remaining = set(range(136))
        melds = []
        fixed_count = index % 5 if fixed_melds is None else fixed_melds
        for _ in range(fixed_count):
            candidates = []
            for kind in range(34):
                copies = sorted(remaining.intersection(range(kind * 4, kind * 4 + 4)))
                if len(copies) >= 3:
                    candidates.append(("pon", [copies]))
                if len(copies) == 4:
                    candidates.append(("closed_kan", [copies]))
            for suit in range(3):
                for start in range(7):
                    groups = [
                        sorted(remaining.intersection(range((suit * 9 + rank) * 4,
                                                            (suit * 9 + rank) * 4 + 4)))
                        for rank in range(start, start + 3)
                    ]
                    if all(groups):
                        candidates.append(("chi", groups))
            kind, groups = randomizer.choice(candidates)
            if kind == "chi":
                tiles = [randomizer.choice(group) for group in groups]
            else:
                tiles = randomizer.sample(groups[0], 3 if kind == "pon" else 4)
            remaining.difference_update(tiles)
            melds.append({"call_kind": kind, "tile37_codes": [tile37(t) for t in tiles]})
        standing = randomizer.sample(
            sorted(remaining), 13 + (index // 5) % 2 - 3 * len(melds)
        )
        requests.append({
            "standing_tile37_codes": [tile37(tile) for tile in standing],
            "fixed_melds": melds,
        })
    return requests


def run(executable: list[str], payload: str, expected_count: int) -> tuple[list, int]:
    start = time.perf_counter_ns()
    process = subprocess.run(
        executable, input=payload, capture_output=True, text=True, check=True
    )
    elapsed = time.perf_counter_ns() - start
    rows = json.loads(process.stdout)["snapshots"]
    if not isinstance(rows, list) or len(rows) != expected_count:
        raise ValueError(f"{executable}: incorrect result count")
    return rows, elapsed


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--go", type=Path, required=True, help="Go batch CLI executable")
    parser.add_argument("--count", type=int, default=1000)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--seed", type=int, default=82671)
    parser.add_argument(
        "--fixed-melds", type=int, choices=range(5),
        help="use a fixed meld count rather than distributing evenly over 0..4",
    )
    args = parser.parse_args()
    if args.count <= 0 or args.repeat <= 0:
        parser.error("--count and --repeat must be positive")

    requests = synthetic_requests(args.count, args.seed, args.fixed_melds)
    payload = json.dumps({"snapshots": requests})
    lean = ROOT / ".lake/build/bin/shanten-fast-experiment"
    commands = [
        ("lean-incremental", [str(lean), "incremental"]),
        ("lean-suit", [str(lean), "suit"]),
        ("go", [str(args.go.resolve())]),
    ]
    expected = None
    for name, command in commands:
        timings = []
        for _ in range(args.repeat):
            rows, elapsed = run(command, payload, len(requests))
            if expected is None:
                expected = rows
            elif rows != expected:
                for index, (actual, baseline) in enumerate(zip(rows, expected, strict=True)):
                    if actual != baseline:
                        raise ValueError(
                            f"{name} disagrees at request {index}: "
                            f"{requests[index]!r}; {actual!r} != {baseline!r}"
                        )
                raise ValueError(f"{name} returned a different result")
            timings.append(elapsed / len(requests) / 1_000_000)
        print(f"{name}: ms/request " + ", ".join(f"{value:.3f}" for value in timings))
    print(
        f"all results agree: count={args.count} seed={args.seed} "
        f"fixed_melds={args.fixed_melds if args.fixed_melds is not None else 'mixed'}"
    )


if __name__ == "__main__":
    main()
