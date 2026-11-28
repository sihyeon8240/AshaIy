"""Editor diagnostics should point to the correct file and line."""

from __future__ import annotations

import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


class EditorCommandTests(unittest.TestCase):
    def test_located_diagnostics_never_include_line_numbers_in_file_names(self):
        matchers = json.loads((ROOT / ".vscode/tasks.json").read_text())["problemMatcher"]
        for line, expected in (
            (
                "books/sample/section.tex:12: warning: legacy label",
                ("books/sample/section.tex", "12"),
            ),
            (
                "build/sample/book.log: error: unresolved reference",
                ("build/sample/book.log", None),
            ),
        ):
            locations = []
            for matcher in matchers:
                pattern = matcher["pattern"]
                match = re.search(pattern["regexp"], line)
                if match:
                    locations.append(
                        (
                            match[pattern["file"]],
                            match[pattern["line"]] if "line" in pattern else None,
                        )
                    )
            self.assertEqual(locations, [expected])
