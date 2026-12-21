# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""CLI regression tests for expected gate comparisons."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "BUILD/check_gate_log.py"
LOG = ROOT / "final/receipts/gate_slab03.log"
TABLE = ROOT / "final/EXPECTED_GATE_LINES.tsv"


class ExpectedGateTest(unittest.TestCase):
    def run_checker(self, *args, ok):
        result = subprocess.run([sys.executable, CHECKER, LOG, *args], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0 if ok else 1, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["ok"], ok)
        return report

    def test_expected_requires_known_component(self):
        for args in ([], ["--component", "slab3"]):
            with self.subTest(args=args):
                report = self.run_checker("--expected", TABLE, *args, ok=False)
                self.assertTrue(report["problems"])

    def test_selected_rows(self):
        lines = TABLE.read_text(encoding="utf-8").splitlines()
        rows = [line for line in lines if line.startswith("slab03\t")]
        with tempfile.TemporaryDirectory() as directory:
            table = Path(directory) / "expected.tsv"
            for invalid in (rows[:1], rows + rows[:1], [rows[0], rows[1].replace("\tyes\t", "\tyse\t")]):
                with self.subTest(rows=invalid):
                    table.write_text("\n".join([lines[0], *invalid]), encoding="utf-8")
                    self.run_checker("--expected", table, "--component", "slab03", ok=False)

            relaxed = rows[0].replace("\tyes\t", "\tno\t").replace("roots=1 ", "roots=2 ")
            table.write_text("\n".join([lines[0], relaxed, rows[1]]), encoding="utf-8")
            report = self.run_checker("--expected", table, "--component", "slab03", ok=True)
            self.assertFalse(report["comparisons"][0]["identical"])

    def test_log_only(self):
        self.assertEqual(self.run_checker(ok=True)["comparisons"], [])
