import json
import subprocess
import unittest
from pathlib import Path

from compare_native import synthetic_requests


EXECUTABLE = (
    Path(__file__).resolve().parents[1]
    / ".lake/build/bin/shanten-fast-experiment"
)
CONTRACT_EXECUTABLE = (
    Path(__file__).resolve().parents[1]
    / ".lake/build/bin/hand-snapshot-shanten"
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
        for algorithm in ("suit", "incremental", "cached-suit"):
            result = self.invoke(algorithm, requests)
            self.assertEqual(result.returncode, 0, result.stderr)
            rows = json.loads(result.stdout)["snapshots"]
            self.assertEqual([row["mentsu_hand_shanten"] for row in rows], [1, 0])
            self.assertTrue(all(not row["seven_pairs_applicable"] for row in rows))
            self.assertTrue(all(not row["thirteen_orphans_applicable"] for row in rows))

    def test_cached_results_reuse_rotated_suits(self):
        codes = [1, 2, 3, 4, 0, 6, 11, 12, 22, 25, 30, 31, 32]
        rotated = [(code + 10) % 30 if code < 30 else code for code in codes]
        requests = [
            {"standing_tile37_codes": tiles, "fixed_melds": []}
            for tiles in (codes, rotated)
        ]
        result = self.invoke("cached-suit", requests)
        self.assertEqual(result.returncode, 0, result.stderr)
        payload = json.loads(result.stdout)
        self.assertEqual(payload["snapshots"][0], payload["snapshots"][1])
        self.assertEqual(payload["cache"], {"hits": 4, "misses": 4, "entries": 4})

    def test_cache_respects_fixed_capacity_and_meld_count(self):
        requests = synthetic_requests(100, 82671, None)
        cached = self.invoke("cached-suit", requests + requests)
        baseline = self.invoke("suit", requests + requests)
        self.assertEqual(cached.returncode, 0, cached.stderr)
        self.assertEqual(baseline.returncode, 0, baseline.stderr)
        payload = json.loads(cached.stdout)
        self.assertEqual(payload["snapshots"], json.loads(baseline.stdout)["snapshots"])
        self.assertGreaterEqual(payload["cache"]["hits"], len(requests) * 4)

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

    @unittest.skipUnless(CONTRACT_EXECUTABLE.is_file(), "build hand-snapshot-shanten first")
    def test_contract_cli_matches_cached_batch(self):
        requests = synthetic_requests(50, 82671, None)
        requests += requests
        expected = self.invoke("cached-suit", requests)
        result = subprocess.run(
            [str(CONTRACT_EXECUTABLE)],
            input=json.dumps({"snapshots": requests}),
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(expected.returncode, 0, expected.stderr)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), {
            "contract_version": "aka37-shanten/v2",
            "snapshots": json.loads(expected.stdout)["snapshots"],
        })

    @unittest.skipUnless(CONTRACT_EXECUTABLE.is_file(), "build hand-snapshot-shanten first")
    def test_contract_cli_rejects_invalid_input(self):
        result = subprocess.run(
            [str(CONTRACT_EXECUTABLE)],
            input=json.dumps({"snapshots": [{
                "standing_tile37_codes": [0, 0, 1, 2, 3, 11, 12, 13, 21, 22, 23, 30, 31],
                "fixed_melds": [],
            }]}),
            capture_output=True, text=True, check=False,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("physical capacity", result.stderr)

    @unittest.skipUnless(CONTRACT_EXECUTABLE.is_file(), "build hand-snapshot-shanten first")
    def test_contract_cli_rejects_arguments(self):
        result = subprocess.run(
            [str(CONTRACT_EXECUTABLE), "unexpected"],
            input='{"snapshots":[]}', capture_output=True, text=True, check=False,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("accepts only --jsonl", result.stderr)

    @unittest.skipUnless(CONTRACT_EXECUTABLE.is_file(), "build hand-snapshot-shanten first")
    def test_contract_cli_jsonl_returns_one_result_per_batch(self):
        requests = synthetic_requests(3, 82671, None)
        batches = [requests[:2], requests[2:], []]
        result = subprocess.run(
            [str(CONTRACT_EXECUTABLE), "--jsonl"],
            input="".join(json.dumps({"snapshots": batch}) + "\n" for batch in batches),
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual(len(lines), len(batches))
        for line, batch in zip(lines, batches, strict=True):
            separate = subprocess.run(
                [str(CONTRACT_EXECUTABLE)], input=json.dumps({"snapshots": batch}),
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(separate.returncode, 0, separate.stderr)
            self.assertEqual(json.loads(line), json.loads(separate.stdout))

    @unittest.skipUnless(CONTRACT_EXECUTABLE.is_file(), "build hand-snapshot-shanten first")
    def test_contract_cli_jsonl_fails_on_invalid_batch(self):
        result = subprocess.run(
            [str(CONTRACT_EXECUTABLE), "--jsonl"],
            input='{"snapshots":[]}\nnot-json\n{"snapshots":[]}\n',
            capture_output=True, text=True, check=False,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(len(result.stdout.splitlines()), 1)
        self.assertIn("hand snapshot shanten calculation failed", result.stderr)
