"""Load ordered Lean topic manifests and render aggregation modules."""

from __future__ import annotations

import re
from pathlib import Path

import yaml

from scripts.books.book_manifest import load_manifest
from scripts.books.contents_manifest import load_book_contents
from scripts.repository.config.validation_patterns import validation_pattern
from scripts.repository.source_reads import read_text, read_yaml

ROOT = Path(__file__).resolve().parents[2]
GENERATED_NOTICE = "-- Generated from Lean module manifests; do not edit."
TOPIC = re.compile(validation_pattern("lean_name"))
CONTENT_MODULE_DIRECTORIES = {"chapters": "Chapters", "appendices": "Appendices"}
GENERATED_MODULE_DIRECTORY = "GeneratedModules"


def load_modules(directory: Path) -> list[str]:
    path = directory / "modules.yml"
    try:
        data = read_yaml(path)
    except (OSError, UnicodeError, yaml.YAMLError) as error:
        raise ValueError(f"{path}: cannot read YAML: {error}") from error
    if not isinstance(data, dict) or set(data) != {"schema_version", "modules"}:
        raise ValueError(f"{path}: expected schema_version and modules fields")
    if type(data["schema_version"]) is not int or data["schema_version"] != 1:
        raise ValueError(f"{path}: schema_version must be 1")
    modules = data["modules"]
    if not isinstance(modules, list):
        raise ValueError(f"{path}: modules must be a list")
    seen: set[str] = set()
    for module in modules:
        if not isinstance(module, str) or not TOPIC.fullmatch(module) or module == "All":
            raise ValueError(f"{path}: invalid topic name: {module!r}")
        if module in seen:
            raise ValueError(f"{path}: duplicate module: {module}")
        seen.add(module)
        if not (directory / f"{module}.lean").is_file():
            raise ValueError(f"{path}: declared Lean source is missing: {module}.lean")
    return modules


def render_assembly(modules: list[str]) -> str:
    imports = [f"public import {module}" for module in modules]
    return "\n".join([GENERATED_NOTICE, "", "module", "", *imports]).rstrip() + "\n"


def book_assembly(root: Path, book: dict) -> dict[Path, str]:
    chapters, appendices = load_book_contents(root / "books" / book["slug"])
    directory = root / "lean/Textbooks" / book["lean_module"]
    book_module = f"Textbooks.{book['lean_module']}"
    expected: dict[Path, str] = {}
    topic_sources: set[Path] = set()
    expected_manifests: set[Path] = set()
    chapter_modules: list[str] = []
    for kind, entries in (("chapters", chapters), ("appendices", appendices)):
        module_directory = CONTENT_MODULE_DIRECTORIES[kind]
        for entry in entries:
            namespace = entry.get("lean_namespace")
            if namespace is None:
                continue
            chapter = directory / module_directory / namespace
            if not chapter.exists():
                continue
            modules = load_modules(chapter)
            expected_manifests.add(chapter / "modules.yml")
            topic_sources.update(chapter / f"{name}.lean" for name in modules)
            if modules:
                chapter_modules.append(f"{book_module}.{GENERATED_MODULE_DIRECTORY}.{module_directory}.{namespace}")
                aggregation = directory / GENERATED_MODULE_DIRECTORY / module_directory / f"{namespace}.lean"
                topic_prefix = f"{book_module}.{module_directory}.{namespace}"
                expected[aggregation] = render_assembly([f"{topic_prefix}.{name}" for name in modules])

    expected[directory / "All.lean"] = render_assembly(chapter_modules)
    orphaned = (set(directory.rglob("*.lean")) - topic_sources - expected.keys()) | (
        set(directory.rglob("modules.yml")) - expected_manifests
    )
    if orphaned:
        raise ValueError(f"{sorted(orphaned)[0]}: unregistered Lean source or manifest")
    return expected


def expected_files(root: Path = ROOT, book: str | None = None) -> dict[Path, str]:
    books = load_manifest(root / "config/books.yml", root)["books"]
    if book and not any(item["slug"] == book for item in books):
        raise ValueError(f"book is not registered in config/books.yml: {book}")
    lean_books = [item for item in books if item.get("lean_module")]
    registered = {item["lean_module"] for item in lean_books}
    for path in (root / "lean/Textbooks").rglob("*"):
        if path.is_file() and (path.suffix == ".lean" or path.name == "modules.yml"):
            owner = path.relative_to(root / "lean/Textbooks").parts[0]
            if owner not in registered:
                raise ValueError(f"{path}: unregistered Lean book")

    imports = [f"public import Textbooks.{item['lean_module']}.All" for item in lean_books]
    root_text = "\n".join([GENERATED_NOTICE, "module", "", *imports]).rstrip() + "\n"
    expected = {root / "lean/Textbooks.lean": root_text}
    for item in lean_books:
        if book is None or item["slug"] == book:
            expected.update(book_assembly(root, item))
    return expected


def stale_files(expected: dict[Path, str]) -> list[Path]:
    return [path for path, text in expected.items() if not path.is_file() or read_text(path) != text]
