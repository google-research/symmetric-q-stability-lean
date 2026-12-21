# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Regression tests for source locations in gate logs."""
from pathlib import Path
import unittest

from BUILD import check_gate_log


class GateDiagnosticsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[1]
        cls.lines = check_gate_log.read_lines(root / "final/receipts/gate_slab03.log")

    def test_error_paths(self):
        for path in ("Probe.lean", "two words/Probe.lean", r"C:\Lean project\Probe.lean"):
            with self.subTest(path=path):
                line = f"{path}:4:7: error(lean.unknownIdentifier): Unknown identifier"
                result = check_gate_log.check(self.lines + [line])
                self.assertFalse(result["ok"])
                self.assertEqual(result["lean_errors"], [line])

    def test_warning_and_summary_are_not_errors(self):
        lines = ["two words/Probe.lean:4:7: warning: unused variable",
                 "two words/Probe.lean:4:7: errors=0"]
        self.assertTrue(check_gate_log.check(self.lines + lines, rc=0)["ok"])
