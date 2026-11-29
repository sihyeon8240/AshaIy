"""Regression tests for LaTeX-to-Lean proof linkage."""

from __future__ import annotations

import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import cast
from unittest.mock import patch

from scripts.lean import proof_links as MODULE
from tests.support.fixtures import book_record, manifest_document, write_yaml

ROOT = Path(__file__).resolve().parents[2]


class ProofLinkTests(unittest.TestCase):
    def books(self, *entries: dict[str, object]) -> dict[str, object]:
        records = []
        for order, entry in enumerate(entries, 1):
            slug = str(entry["slug"])
            record = book_record(cast(str, entry["slug"]))
            record.update({"version": "0.1.0", "label_prefix": slug[:2], "order": order * 10, **entry})
            records.append(record)
            book = self.root / "books" / slug / "book.tex"
            book.parent.mkdir(parents=True, exist_ok=True)
            book.touch()
        return manifest_document(records)

    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        tex = self.root / "books/sample/chapters/start/result.tex"
        tex.parent.mkdir(parents=True)
        tex.write_text(
            r"\begin{theorem}\label{sa:thm:result}Result.\end{theorem}" "\n",
            encoding="utf-8",
        )
        self.write_yaml(
            "config/books.yml",
            self.books({"slug": "sample", "label_prefix": "sa", "lean_module": "Sample"}),
        )
        self.write_yaml(
            "books/sample/chapters/chapters.yml",
            {
                "schema_version": 1,
                "chapters": [{"slug": "start", "title": "Start", "lean_namespace": "Start"}],
            },
        )
        self.write_yaml("lean/Textbooks/Sample/Chapters/Start/proofs.yml", {"proofs": []})
        self.entry = {
            "id": "sa:thm:result",
            "declaration": "Sample.Start.result",
        }

    def test_multiple_proofs_reuse_one_source_scan(self) -> None:
        source = self.root / "books/sample/chapters/start/result.tex"
        source.write_text(
            "\\begin{theorem}\\label{sa:thm:result}Result.\\end{theorem}\n"
            "\\begin{lemma}\\label{sa:lem:other}Other.\\end{lemma}\n",
            encoding="utf-8",
        )
        self.write_yaml(
            "lean/Textbooks/Sample/Chapters/Start/proofs.yml",
            {
                "proofs": [
                    self.entry,
                    {"id": "sa:lem:other", "declaration": "Sample.Start.other"},
                ]
            },
        )
        reads = []
        original = Path.read_text

        def tracked(path, *args, **kwargs):
            if path == source:
                reads.append(path)
            return original(path, *args, **kwargs)

        with patch.object(Path, "read_text", tracked):
            errors, proofs = MODULE.validate_index(self.root)
        self.assertEqual(errors, [])
        self.assertEqual(len(proofs), 2)
        self.assertEqual(reads, [source])

    def write_yaml(self, path: str, data: object) -> None:
        write_yaml(self.root / path, data)

    def errors(self, entries: list[object]) -> list[str]:
        self.write_yaml(
            "lean/Textbooks/Sample/Chapters/Start/proofs.yml",
            {"proofs": entries},
        )
        return MODULE.validate_index(self.root)[0]

    def test_non_string_proof_fields_are_reported_without_tracebacks(self) -> None:
        for data in ({7: True, "proofs": []}, {"proofs": [{7: True}]}):
            with self.subTest(data=data):
                self.write_yaml("lean/Textbooks/Sample/Chapters/Start/proofs.yml", data)
                errors, _ = MODULE.validate_index(self.root)
                self.assertTrue(
                    any("field names must be strings" in error for error in errors),
                    errors,
                )

    def test_valid_entry(self) -> None:
        self.assertEqual(self.errors([self.entry]), [])

    def test_proof_in_chapter_named_generated_indexes(self) -> None:
        chapters = self.root / "books/sample/chapters"
        manifest = chapters / "chapters.yml"
        manifest.write_text(manifest.read_text().replace("slug: start", "slug: generated-indexes"))
        (chapters / "start").rename(chapters / "generated-indexes")
        self.assertEqual(self.errors([self.entry]), [])

    def test_shard_identity_is_derived_from_path(self) -> None:
        self.write_yaml(
            "lean/Textbooks/Sample/Chapters/Start/proofs.yml",
            {
                "book": "sample",
                "chapter": "start",
                "proofs": [self.entry],
            },
        )
        errors = MODULE.validate_index(self.root)[0]
        self.assertTrue(any("unknown fields: book, chapter" in error for error in errors))

    def test_missing_index_is_optional(self) -> None:
        path = self.root / "lean/Textbooks/Sample/Chapters/Start/proofs.yml"
        path.unlink()
        errors, proofs = MODULE.load_proof_index(self.root)
        self.assertEqual(proofs, [])
        self.assertEqual(errors, [])

    def test_comparison_rejects_removing_a_populated_index(self) -> None:
        name = "lean/Textbooks/Sample/Chapters/Start/proofs.yml"
        path = self.root / name

        def git(*arguments: str) -> None:
            subprocess.run(["git", *arguments], cwd=self.root, check=True, capture_output=True)

        git("init", "-q")
        git("add", name)
        git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-qm", "empty index")
        self.write_yaml(name, {"proofs": [self.entry]})
        git("add", name)
        git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-qm", "register a proof")
        path.unlink()
        errors, _ = MODULE.load_proof_index(self.root, base="HEAD")
        self.assertTrue(any("removed a registered proof index" in error for error in errors))
        self.assertEqual(MODULE.load_proof_index(self.root, base="HEAD~1"), ([], []))
        self.write_yaml(name, {"proofs": []})
        self.assertEqual(MODULE.load_proof_index(self.root, base="HEAD"), ([], []))

    def test_unregistered_index_is_rejected(self) -> None:
        for path in (
            "books/unknown/chapters/start/proofs.yml",
            "lean/Textbooks/Sample/Chapters/Other/proofs.yml",
            "lean/Textbooks/Sample/Appendices/Tables/proofs.yml",
            "books/sample/proofs.yml",
            "lean/Textbooks/Sample/Chapters/Start/nested/proofs.yml",
            "books/sample/chapters/start/proofs.yml",
        ):
            with self.subTest(path=path):
                self.write_yaml(path, {"proofs": []})
                errors, _ = MODULE.load_proof_index(self.root)
                self.assertIn(f"{path}: unregistered proof index", errors)
                (self.root / path).unlink()

    def test_invalid_index_schema_is_rejected(self) -> None:
        for data, message in (
            ([], "root must be a mapping"),
            ({}, "'proofs' must be a list"),
            ({"proofs": {}}, "'proofs' must be a list"),
            ({"proofs": [None]}, "must be a mapping"),
        ):
            with self.subTest(data=data):
                self.write_yaml("lean/Textbooks/Sample/Chapters/Start/proofs.yml", data)
                errors, _ = MODULE.load_proof_index(self.root)
                self.assertTrue(any(message in error for error in errors))

    def test_indexes_follow_book_and_contents_order(self) -> None:
        self.write_yaml(
            "config/books.yml",
            self.books({"slug": "zulu", "lean_module": "Zulu"}, {"slug": "alpha", "lean_module": "Alpha"}),
        )
        (self.root / "lean/Textbooks/Sample/Chapters/Start/proofs.yml").unlink()
        expected = []
        for slug, module in (("zulu", "Zulu"), ("alpha", "Alpha")):
            self.write_yaml(
                f"books/{slug}/chapters/chapters.yml",
                {
                    "schema_version": 1,
                    "chapters": [
                        {"slug": "start", "title": "Start", "lean_namespace": "Start"},
                        {"slug": "next", "title": "Next", "lean_namespace": "NextChapter"},
                    ],
                    "appendices": [
                        {
                            "slug": "tables",
                            "title": "Tables",
                            "lean_namespace": "Tables",
                        }
                    ],
                },
            )
            for directory in (
                "Chapters/Start",
                "Chapters/NextChapter",
                "Appendices/Tables",
            ):
                path = f"lean/Textbooks/{module}/{directory}/proofs.yml"
                self.write_yaml(path, {"proofs": [self.entry]})
                expected.append(path)
        errors, proofs = MODULE.load_proof_index(self.root)
        self.assertEqual(errors, [])
        self.assertEqual([entry["source"] for entry in proofs], expected)
        self.assertEqual(proofs[-1]["kind"], "appendices")
        self.assertEqual((proofs[1]["book"], proofs[1]["chapter"]), ("zulu", "next"))

    def test_duplicate_latex_label_is_rejected(self) -> None:
        duplicate = self.root / "books/sample/chapters/start/duplicate.tex"
        duplicate.write_text("\\label{sa:thm:result}\n", encoding="utf-8")
        errors = self.errors([self.entry])
        self.assertTrue(any("duplicate LaTeX label" in error for error in errors))

    def test_missing_tex_label_is_rejected(self) -> None:
        self.entry["id"] = "sa:thm:other"
        errors = self.errors([self.entry])
        self.assertTrue(any("label is absent" in error for error in errors))

    def test_commented_label_is_rejected_and_multiline_label_is_accepted(self) -> None:
        tex = self.root / "books/sample/chapters/start/result.tex"
        tex.write_text("% \\label{sa:thm:result}\n", encoding="utf-8")
        self.assertTrue(any("label is absent" in error for error in self.errors([self.entry])))
        tex.write_text(
            "\\begin{theorem}\n\\label\n  {sa:thm:result}\n\\end{theorem}\n",
            encoding="utf-8",
        )
        self.assertEqual(self.errors([self.entry]), [])

    def test_label_must_belong_to_a_result_environment(self) -> None:
        tex = self.root / "books/sample/chapters/start/result.tex"
        for body in (
            r"\section{Heading}\label{sa:thm:result}",
            r"\begin{definition}\label{sa:thm:result}\end{definition}",
            r"\begin{theorem}\end{theorem}\label{sa:thm:result}",
            r"\begin{theorem}\begin{equation}\label{sa:thm:result}"
            r"\end{equation}\end{theorem}",
        ):
            with self.subTest(body=body):
                tex.write_text(body + "\n")
                self.assertTrue(any("theorem environment" in error for error in self.errors([self.entry])))

    def test_literal_result_is_absent_from_proof_index_sources(self) -> None:
        tex = self.root / "books/sample/chapters/start/result.tex"
        tex.write_text(
            r"\begin{lean}\begin{theorem}\label{sa:thm:result}"
            r"\end{theorem}\end{lean}" + "\n"
        )
        self.assertTrue(any("label is absent" in error for error in self.errors([self.entry])))

    def test_appendix_shard_owns_its_sources_and_namespace(self) -> None:
        source = self.root / "books/sample/appendices/tables/result.tex"
        source.parent.mkdir(parents=True)
        source.write_text(r"\begin{lemma}\label{sa:lem:extra}Extra.\end{lemma}" + "\n")
        entry = {"id": "sa:lem:extra", "declaration": "Sample.Appendices.Tables.extra"}
        self.write_yaml(
            "books/sample/chapters/chapters.yml",
            {
                "schema_version": 1,
                "chapters": [{"slug": "start", "title": "Start", "lean_namespace": "Start"}],
                "appendices": [{"slug": "tables", "title": "Tables", "lean_namespace": "Tables"}],
            },
        )
        shard = "lean/Textbooks/Sample/Appendices/Tables/proofs.yml"
        self.write_yaml(shard, {"proofs": [entry]})
        self.assertEqual(MODULE.validate_index(self.root)[0], [])
        self.write_yaml(shard, {"proofs": [dict(entry, declaration="Sample.Start.extra")]})
        self.assertTrue(any("namespace" in error for error in MODULE.validate_index(self.root)[0]))
        self.write_yaml(shard, {"proofs": [self.entry]})
        self.assertTrue(any("outside shard" in error for error in MODULE.validate_index(self.root)[0]))

    def test_duplicate_declaration_is_rejected(self) -> None:
        duplicate = dict(self.entry, id="sa:lem:result")
        errors = self.errors([self.entry, duplicate])
        self.assertTrue(any("duplicate Lean declaration" in error for error in errors))

    def test_explicit_tex_path_is_rejected(self) -> None:
        self.entry["tex"] = "chapters/start/result.tex"
        errors = self.errors([self.entry])
        self.assertTrue(any("unknown fields: tex" in error for error in errors))

    def test_shard_owned_entry_fields_are_rejected(self) -> None:
        self.entry["book"] = "sample"
        errors = self.errors([self.entry])
        self.assertTrue(any("shard-owned fields" in error for error in errors))

    def test_label_outside_shard_chapter_is_rejected(self) -> None:
        original = self.root / "books/sample/chapters/start/result.tex"
        original.write_text("No label.\n", encoding="utf-8")
        moved = self.root / "books/sample/chapters/other/result.tex"
        moved.parent.mkdir(parents=True)
        moved.write_text("\\label{sa:thm:result}\n", encoding="utf-8")
        errors = self.errors([self.entry])
        self.assertTrue(any("outside shard chapter" in error for error in errors))

    def test_book_prefix_and_namespace_are_enforced(self) -> None:
        self.entry["id"] = "xx:thm:result"
        self.entry["declaration"] = "Other.Chapter01.result"
        errors = self.errors([self.entry])
        self.assertTrue(any("does not use book prefix" in error for error in errors))
        self.assertTrue(any("outside the book namespace" in error for error in errors))

    def test_legacy_namespace_is_rejected(self) -> None:
        self.entry["declaration"] = "Textbooks.Sample.Start.result"
        self.assertTrue(any("outside the book namespace" in error for error in self.errors([self.entry])))

    def test_wrong_chapter_namespace_is_rejected(self) -> None:
        self.entry["declaration"] = "Sample.Next.result"
        self.assertTrue(any("outside the book namespace" in error for error in self.errors([self.entry])))

    def test_topic_layout(self) -> None:
        lean = self.root / "lean"
        module = lean / "Textbooks/Sample"
        module.mkdir(parents=True, exist_ok=True)
        (lean / "Textbooks.lean").write_text("module\n\npublic import Textbooks.Sample.All\n")
        entry = module / "All.lean"
        for path, valid in (
            ("GeneratedModules/Chapters/Start.lean", True),
            ("GeneratedModules/Appendices/Tables.lean", True),
            ("GeneratedModules/Other/Tables.lean", False),
            ("Chapters/Start.lean", False),
            ("Chapters/Generated/Start/Topic.lean", False),
            ("Chapters/Generated/Topic.lean", True),
            ("Chapters/GeneratedModules/Topic.lean", True),
            ("Chapters/Start/WellOrdering.lean", True),
            ("Start/WellOrdering.lean", False),
            ("Appendices/Tables/WellOrdering.lean", True),
            ("Appendix1/WellOrdering.lean", False),
            ("Chapter01.lean", False),
            ("WellOrdering.lean", False),
            ("Chapters/Chapter1/WellOrdering.lean", False),
            ("Chapters/Start/All.lean", False),
            ("Chapters/Start/well_ordering.lean", False),
        ):
            with self.subTest(path=path):
                source = module / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text("")
                imported = ".".join(Path(path).with_suffix("").parts)
                entry.write_text(f"import Textbooks.Sample.{imported}\n")
                errors = MODULE.validate_import_boundaries(self.root)
                if valid:
                    self.assertEqual(errors, [])
                else:
                    self.assertTrue(any("ChapterName/Topic.lean" in error for error in errors))
                source.unlink()

    def test_unreachable_lean_source_is_rejected(self) -> None:
        self.write_yaml(
            "config/books.yml",
            self.books({"slug": "sample", "label_prefix": "sa", "lean_module": "Sample"}),
        )
        lean = self.root / "lean"
        module = lean / "Textbooks/Sample"
        module.mkdir(parents=True, exist_ok=True)
        (lean / "Textbooks.lean").write_text("module\n\npublic import Textbooks.Sample.All\n", encoding="utf-8")
        (module / "All.lean").write_text("", encoding="utf-8")
        (module / "Chapters/Start/Orphan.lean").write_text("", encoding="utf-8")
        errors = MODULE.validate_import_boundaries(self.root)
        self.assertTrue(any("not reachable from Textbooks" in error for error in errors))

    def test_shared_foundation_source_is_rejected(self) -> None:
        self.write_yaml(
            "config/books.yml",
            self.books({"slug": "sample", "label_prefix": "sa", "lean_module": "Sample"}),
        )
        foundation = self.root / "lean/Textbooks/Foundation.lean"
        foundation.write_text("", encoding="utf-8")
        errors = MODULE.validate_import_boundaries(self.root)
        self.assertTrue(any("outside a registered textbook namespace" in error for error in errors))

    def test_cross_book_import_is_rejected(self) -> None:
        self.write_yaml(
            "config/books.yml",
            self.books(
                {
                    "slug": "analysis",
                    "label_prefix": "an",
                    "lean_module": "MathematicalAnalysis",
                },
                {
                    "slug": "algebra",
                    "label_prefix": "al",
                    "lean_module": "LinearAlgebra",
                },
            ),
        )
        textbooks = self.root / "lean/Textbooks"
        for module in ("MathematicalAnalysis", "LinearAlgebra"):
            (textbooks / module).mkdir(parents=True)
        source = textbooks / "MathematicalAnalysis/Chapters/BasicTopology/WellOrdering.lean"
        source.parent.mkdir(parents=True)
        imports = [
            f"import{separator}Textbooks.LinearAlgebra.All\n"
            for separator in (" ", "\n  ", " /- explanatory comment -/\n  ")
        ]
        imports.extend(
            (
                "import «Textbooks».LinearAlgebra.All\n",
                "public import Textbooks.«LinearAlgebra».All\n",
                "module\nimport all Textbooks.LinearAlgebra.All\n",
                "module\nmeta import Textbooks.LinearAlgebra.All\n",
                "module\nmeta import all Textbooks.LinearAlgebra.All\n",
            )
        )
        for text in imports:
            source.write_text(text, encoding="utf-8")
            errors = MODULE.validate_import_boundaries(self.root)
            self.assertTrue(any("cross-book import" in error for error in errors), errors)
        source.write_text(
            '-- import Textbooks.LinearAlgebra.All\ndef sample := r#"import Textbooks.LinearAlgebra.All"#\n'
        )
        self.assertFalse(any("cross-book import" in error for error in MODULE.validate_import_boundaries(self.root)))


if __name__ == "__main__":
    unittest.main()
