import json
import subprocess
import unittest
from pathlib import Path


EXECUTABLE = (
    Path(__file__).resolve().parents[1]
    / ".lake/build/bin/shanten-fast-experiment"
)


@unittest.skipUnless(EXECUTABLE.is_file(), "build shanten-fast-experiment first")
class NativeExperimentTests(unittest.TestCase):
    def invoke(self, algorithm, requests):
        return subprocess.run(
            [str(EXECUTABLE), algorithm],
            input=json.dumps({"snapshots": requests}),
            capture_output=True,
            text=True,
            check=False,
        )

    def test_capacity_blocked_pair_matches_proven_examples(self):
        sequences = [
            {"call_kind": "chi", "tile37_codes": [1, 2, 3]},
            {"call_kind": "chi", "tile37_codes": [11, 12, 13]},
            {"call_kind": "chi", "tile37_codes": [21, 22, 23]},
        ]
        requests = [
            {
                "standing_tile37_codes": [30],
                "fixed_melds": [
                    {"call_kind": "pon", "tile37_codes": [tile, tile, tile]},
                    *sequences,
                ],
            }
            for tile in (30, 31)
        ]
        for algorithm in ("suit", "incremental"):
            result = self.invoke(algorithm, requests)
            self.assertEqual(result.returncode, 0, result.stderr)
            rows = json.loads(result.stdout)["snapshots"]
            self.assertEqual([row["mentsu_hand_shanten"] for row in rows], [1, 0])
            self.assertTrue(all(not row["seven_pairs_applicable"] for row in rows))
            self.assertTrue(all(not row["thirteen_orphans_applicable"] for row in rows))

    def test_rejects_multiple_red_fives(self):
        request = {
            "standing_tile37_codes": [0, 0, 1, 2, 3, 11, 12, 13, 21, 22, 23, 30, 31],
            "fixed_melds": [],
        }
        result = self.invoke("incremental", [request])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("physical capacity", result.stderr)

    def test_chi_tile_order_does_not_change_result(self):
        requests = [
            {
                "standing_tile37_codes": [30, 30, 30, 31, 31, 31, 32, 32, 32, 33, 33],
                "fixed_melds": [{"call_kind": "chi", "tile37_codes": tiles}],
            }
            for tiles in ([1, 2, 3], [3, 1, 2])
        ]
        result = self.invoke("incremental", requests)
        self.assertEqual(result.returncode, 0, result.stderr)
        first, second = json.loads(result.stdout)["snapshots"]
        self.assertEqual(first, second)
        self.assertEqual(first["mentsu_hand_shanten"], -1)

    def test_rejects_unknown_algorithm_with_empty_batch(self):
        result = self.invoke("unknown", [])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unknown algorithm", result.stderr)
