"""Load the sharded LaTeX-to-Lean proof index."""

from __future__ import annotations

import subprocess
from pathlib import Path
from typing import Any

import yaml

from scripts.books.book_manifest import load_manifest
from scripts.books.contents_manifest import load_book_contents
from scripts.lean.lean_manifest import CONTENT_MODULE_DIRECTORIES
from scripts.repository.source_reads import field_mapping, read_yaml

SHARD_FIELDS = {"proofs"}


def load_yaml(path: Path) -> dict[str, Any]:
    try:
        data = read_yaml(path)
    except FileNotFoundError as error:
        raise ValueError(f"YAML file not found: {path}") from error
    except yaml.YAMLError as error:
        raise ValueError(f"invalid YAML in {path}: {error}") from error
    return field_mapping(data, f"{path} root")


def deleted_proof_indexes(root: Path, base: str, expected: set[Path]) -> list[str]:
    if not base or set(base) == {"0"}:
        return []
    deleted = subprocess.check_output(
        ["git", "diff", "--name-only", "--diff-filter=D", "-z", "--end-of-options", base, "--", "lean/Textbooks"],
        cwd=root,
        text=True,
    )
    errors = []
    for name in deleted.split("\0"):
        if not name or root / name not in expected:
            continue
        previous = subprocess.check_output(["git", "show", f"{base}:{name}"], cwd=root, text=True)
        if yaml.safe_load(previous) != {"proofs": []}:
            errors.append(f"{name}: removed a registered proof index. Set proofs: [] to remove its links explicitly.")
    return errors


def load_proof_index(
    root: Path, *, books: list[dict[str, Any]] | None = None, base: str = ""
) -> tuple[list[str], list[dict[str, Any]]]:
    """Load proof shards in deterministic book/chapter order."""
    errors: list[str] = []
    if books is None:
        try:
            books = load_manifest(root / "config/books.yml", root)["books"]
        except ValueError as error:
            return [str(error)], []

    assert books is not None
    textbooks = root / "lean/Textbooks"
    owners: dict[Path, tuple[str, str, str]] = {}
    for book in books:
        slug = book["slug"]
        try:
            chapters, appendices = load_book_contents(root / "books" / slug)
        except ValueError as error:
            errors.append(str(error))
            continue
        module = book.get("lean_module")
        if module is None:
            continue
        for kind, entries in (("chapters", chapters), ("appendices", appendices)):
            directory = textbooks / module / CONTENT_MODULE_DIRECTORIES[kind]
            for entry in entries:
                namespace = entry.get("lean_namespace")
                if namespace is not None:
                    owners[directory / namespace / "proofs.yml"] = (slug, kind, entry["slug"])

    expected = set(owners)
    errors.extend(deleted_proof_indexes(root, base, expected))
    actual = set(textbooks.rglob("proofs.yml")) | set((root / "books").rglob("proofs.yml"))
    for path in sorted(actual - expected):
        errors.append(f"{path.relative_to(root)}: unregistered proof index")

    proofs: list[dict[str, Any]] = []
    for path, (book_slug, kind, chapter_slug) in owners.items():
        if not path.exists() and not path.is_symlink():
            continue
        relative = path.relative_to(root)
        try:
            shard = load_yaml(path)
        except ValueError as error:
            errors.append(str(error))
            continue
        unknown = set(shard) - SHARD_FIELDS
        if unknown:
            errors.append(f"{relative} contains unknown fields: {', '.join(sorted(unknown))}")
        entries = shard.get("proofs")
        if not isinstance(entries, list):
            errors.append(f"{relative} 'proofs' must be a list")
            continue
        for number, entry in enumerate(entries, start=1):
            try:
                entry = field_mapping(entry, f"{relative} proof entry {number}")
            except ValueError as error:
                errors.append(str(error))
                continue
            shard_owned = {"book", "chapter", "source", "kind"} & set(entry)
            if shard_owned:
                errors.append(
                    f"{relative} proof entry {number} contains shard-owned fields: {', '.join(sorted(shard_owned))}"
                )
            enriched = dict(entry)
            enriched["book"] = book_slug
            enriched["chapter"] = chapter_slug
            enriched["kind"] = kind
            enriched["source"] = str(relative)
            proofs.append(enriched)
    return errors, proofs
