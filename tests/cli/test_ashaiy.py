"""Public CLI parsing, checkout discovery, and selection boundaries."""

from __future__ import annotations

import contextlib
import io
import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts.cli.repository_cli import build_parser
from tests.support.fixtures import book_record, copy_file

ROOT = Path(__file__).resolve().parents[2]


class AshaiyTests(unittest.TestCase):
    def test_book_selection_prefers_exact_slugs_and_rejects_ambiguous_or_unknown_prefixes(self):
        books = [
            book_record("linear", label_prefix="li"),
            book_record("linear-analysis", label_prefix="lan"),
        ]
        with patch("scripts.books.book_manifest.load_manifest", return_value={"books": books}):
            parser = build_parser()
            for selector, expected in (
                ("linear", "linear"),
                ("lan", "linear-analysis"),
                ("linear-a", "linear-analysis"),
            ):
                with self.subTest(selector=selector):
                    self.assertEqual(parser.parse_args(["book", "build", "--book", selector]).book, expected)
            for selector, diagnostic in (("lin", "ambiguous book"), ("missing", "unknown book")):
                with self.subTest(selector=selector), contextlib.redirect_stderr(io.StringIO()) as stderr:
                    with self.assertRaises(SystemExit) as error:
                        parser.parse_args(["book", "build", "--book", selector])
                    self.assertEqual(error.exception.code, 2)
                    self.assertIn(diagnostic, stderr.getvalue())

    def test_path_entry_point_works_from_subdirectory_and_preserves_file_paths(self):
        with tempfile.TemporaryDirectory(prefix="ashaiy checkout ") as directory:
            root = Path(directory)
            shutil.copytree(
                ROOT / "scripts",
                root / "scripts",
                ignore=shutil.ignore_patterns("__pycache__"),
            )
            binary = root / "bin/ashaiy"
            binary.parent.mkdir()
            copy_file(ROOT / "scripts/ashaiy_launcher.sh", binary)
            book = root / "books/sample"
            book.mkdir(parents=True)
            (root / "scripts/repository/formatting/format_code.py").write_text(
                'import sys\nfrom pathlib import Path\nPath("captured").write_text(sys.argv[-1])\n'
            )
            environment = {
                **os.environ,
                "ASHAIY_ROOT": str(root),
                "PATH": f"{binary.parent}:{os.environ['PATH']}",
            }
            result = subprocess.run(
                ["ashaiy", "book", "list", "--format", "json"],
                cwd=book,
                env={**environment, "ASHAIY_ROOT": str(ROOT)},
                capture_output=True,
                text=True,
                timeout=15,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("linear-algebra", [record["slug"] for record in json.loads(result.stdout)])
            result = subprocess.run(
                ["ashaiy", "format", "py", "--file", "draft space.py"],
                cwd=book,
                env=environment,
                capture_output=True,
                text=True,
                timeout=15,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual((root / "captured").read_text(), str(book / "draft space.py"))
