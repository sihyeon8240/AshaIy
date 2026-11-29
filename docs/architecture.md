# Repository architecture

Each directory under `books/` owns an independently readable and buildable
textbook. Keep mathematical sections book-local. Books share styles, templates,
automation, and one pinned Lean project. Use the
[developer workflow](developer-workflow.md) for commands and the
[maintainer guide](maintainer-guide.md) for publication and recovery.

## Top-level directories

| Directory | Responsibility |
|---|---|
| `books/` | Textbook assembly, content, frontmatter, and bibliography |
| `common/` | Shared LaTeX styles, assets, and templates |
| `config/` | Book registry, toolchain pins, shared policy, and validation schemas |
| `scripts/` and `tests/` | Repository automation and its tests |
| `lean/` | Pinned Lake project and book-owned formalizations |
| `site/` | Website source and generated book data |
| `.devcontainer/` and `.github/` | Development container, CI, release, and contributor templates |
| `docs/` | Guides indexed by the [documentation map](README.md) |

## Book assembly and file responsibilities

```text
books/<slug>/
├── chapters/
│   ├── chapters.yml
│   └── <name>/
│       ├── sections.yml
│       └── section-name.tex
└── appendices/
    ├── appendices.yml
    └── <name>/
        ├── sections.yml
        └── section-name.tex
```

`config/books.yml` registers books. Each book has an ordered `chapters` list
in `chapters/chapters.yml` and, when needed, an ordered `appendices` list in
`appendices/appendices.yml`. Each chapter or appendix has an ordered
`sections.yml`. List position determines printed numbering. Stable slugs
name paths, and an optional UpperCamelCase `lean_namespace` identifies the
corresponding Lean source.

The contents generator renders `book.tex` from `common/templates/book.tex`,
the registry, and the chapter and appendix manifests. It also renders
`generated-indexes/{chapters,appendices}/<slug>.tex` from `sections.yml` with the
chapter, section, and input commands. Nonempty appendices use `\appendix`
before `\backmatter`. Each logical section occupies one `section-name.tex` with
content and labels. Chapter and section commands and package loads belong in
assembly or shared styles. See the [authoring procedure](writing-guide.md#book-structure-and-manifests).

The book owns `resources/references.bib` and any local `resources/macros.yml`.
Optional `cover.tex` and `preface.tex` belong beside `book.tex`. TeX finds them
before the shared templates and uses the shared defaults when local files are
absent. Commit book-owned overrides when provided. Preserve the fallback for
intentionally absent local-only assets.

### Declarative contents contract

Contents manifests use `schema_version: 1` and nonempty ordered lists. Chapter
and appendix slugs begin with a letter and use lowercase letters and digits
separated by single hyphens. Section slugs may also contain internal ASCII
apostrophes, as in `wilson's-theorem`. The section slug `index` is reserved.
Titles are nonempty, brace-balanced, single-line LaTeX strings.

Rename a slug with its source path, reorder via YAML, and regenerate. Source
checks reject unknown fields, duplicate slugs, missing manifests or sources,
orphan files, and stale assembly. `scripts/books/contents_manifest.py` owns
validation and rendering.

## Macro declarations

`common/styles/macros.yml` and optional `books/<slug>/resources/macros.yml` own
the shared and book-local packages and formatter signatures. `textbook.sty`
loads mathematical packages and shared generated macros. `book.tex` conditionally
loads the book-local package. `core.sty` owns typography and display-style math
hooks. See the [macro guide](macros.md).

## Theorem declarations

`common/styles/theorems.yml` owns environments, counters, reference names, and
layout. `theorems.sty` loads dependencies and implements conditional list
headings before loading the generated declarations. The formatter and
documentation check use this manifest. Lean coverage follows its own policy.
See the [theorem guide](theorems.md).

## Shared runtime configuration

| Canonical input | Uses |
|---|---|
| `config/toolchain.env` | Docker, CI Python, Lean, and Python tooling versions |
| `config/python-dependencies.txt` and `config/Gemfile.lock` | Reviewed Python dependency versions and frozen Ruby resolution |
| `config/container-image.txt` | Local and Dev Container image pin |
| `config/image-build.json` | Image inputs, content tags, platform matrix, and index checks |
| `config/texlive.profile` and `config/texlive-packages.txt` | TeX Live installation and package set |
| `config/ignore-patterns.yml` | Git, Docker, and VS Code exclusions |
| `.editorconfig` | Source whitespace and shell formatting |
| `config/schema-associations.json` | CLI schema targets and VS Code associations |
| `config/validation-patterns.json` | Shared Python, schema, and shell validation patterns |
| `config/books.yml` | Book metadata, automation flags, and editor and issue-form book choices |
| `.vscode/extensions.json` | Optional workspace extension recommendations |

Run `ashaiy config generate` after editing synchronized inputs and commit the
updated consumers, including `config/generated/`. Use `ashaiy config check` to
verify them. The shared preface's `common/templates/formalization-versions.tex`
takes Lean from `config/toolchain.env` and Mathlib's tag and exact commit from
`lean/lake-manifest.json`. Commit that output with changes to either source.

The shared pattern loader resolves `${name}` references. Python uses unanchored
fragments, and synchronization writes anchored patterns to schemas marked with
`$comment: "validation-pattern: <name>"` and Bash assignments marked with
`# validation-pattern: <name>`. Keep semantic validation and local parser or
formatter expressions with their callers.

### Configuration consumer boundaries

| Consumer | Synchronization scope |
|---|---|
| Runtime readers | Read the canonical input directly when the runtime can supply it |
| Fully generated files | Own the whole output, including `lean/lean-toolchain`, `.github/requirements-ci.txt`, and generated exclusion files |
| Editor and container files | Own the image, cache mounts, book choices, schema associations, and configured exclusions. Preserve other settings and mounts. |
| TOML files | Own the Mathlib revision in `lean/lakefile.toml` and the Python versions in `config/pyproject.toml` and `config/ty.toml`. Preserve Lean options and check policy. |

VS Code uses Git ignore rules for search and Explorer. Its `vscode-cache`
profile controls watchers, Pylance exclusions, and Workshop root discovery.
The book registry supplies the Workshop root candidates. The Dev Container
configuration supplies automatic extension installation.

Source mutations coordinate through an advisory lock in `build/locks/` and
compare observed bytes before installation. The shared writer replaces each
file atomically, preserving permissions and symlinks. It rolls back on
exceptions while preserving later edits.
Multiple replacements can be interrupted between files. If rollback fails,
the error reports originals and a path index under `build/recovery/`. Check
mode leaves sources and locks untouched.
See [atomicity](build-design.md#content-addressed-builds-and-atomicity).

## Metadata and automation

Readers use `scripts/books/book_manifest.py` to load `config/books.yml`.
`books.py` supplies the registry CLI. The [registry guide](site-metadata.md#registry-fields)
defines field semantics, including the requirement that a site-enabled book
also be build-enabled. PDF planning combines registry state, Git changes, and
TeX dependencies. Ambiguous inputs select all build-enabled books. The site
publishes the site-enabled subset. Workflows own execution gates and permissions.

## Generated files and local outputs

Edit the canonical input, regenerate, and commit synchronized files together.

| Output | Canonical input or producer | Git policy |
|---|---|---|
| `book.tex` and `generated-indexes/` | `ashaiy contents generate` and contents manifests | Commit |
| Lean project, book, and contents aggregations | Lean generation via `ashaiy generated generate` | Commit |
| `generated-common-macros.sty` and `generated-book-macros.sty` | `ashaiy macros generate` and macro manifests | Commit |
| `generated-theorems.sty` | `ashaiy theorems generate` and `theorems.yml` | Commit |
| Synchronized configuration | `ashaiy config generate` | Commit |
| `site/assets/ashaiy-logo.svg` | `common/styles/logo.sty` and `common/templates/artwork.tex` | Commit |
| `site/_data/books.json` and `site/books/*.html` | `ashaiy site generate` and proof coverage | Ignored |
| CLI output and Workshop previews | `build/` and `vscode-build/`, respectively | Ignored |
| Tool caches and Lake dependencies | `.cache/`, `.hypothesis/`, and `lean/.lake/` | Ignored |

The Dev Container mounts the cache roots as named volumes. Checkout and image
profiles have separate volumes, and the Lake volume also follows the Lean
version. Sources and build output stay on the checkout bind mount. Home
changes survive container stops and need to be saved before a rebuild.
The terminal runner stores profiles and its preparation lock under
`${XDG_CACHE_HOME:-$HOME/.cache}/ashaiy-devcontainers/<repository-id>`. Cache
cleanup preserves that directory and the legacy terminal home under
`${XDG_CACHE_HOME:-$HOME/.cache}/ashaiy-container/<repository-id>`.

CI maintains the `generated-pdfs` snapshot branch separately from source
branches. See [publication and recovery](maintainer-guide.md#site-publication-checklist).

## Naming conventions

Use `snake_case.py` and `snake_case.sh` for source files. Public names such as
`ashaiy` and hyphenated CLI options retain their names. Keep book and contents
slugs stable when reordering. See the [contents contract](#declarative-contents-contract).

### Labels

Labels are repository-global. Take the prefix from the owning book's
`label_prefix` in `config/books.yml`. Use a hyphen-separated descriptive
component with ASCII letters and digits. Capitalization can preserve notation
such as `R`, `Q`, or `N`.

## Formal verification boundary

The [formalization guide](formalization.md) owns dependency rules, source layout,
prerequisites, and proof links. Book prerequisite policies live at
`lean/Textbooks/<Book>/formalization.md`. Topic sources and `modules.yml` live in
each book's chapter or appendix directory, alongside `proofs.yml` when it has
registered results. Generated chapter and appendix aggregations live under
`GeneratedModules/`. The [writing guide](writing-guide.md#paired-mathematical-exposition-and-lean-code)
owns the printed explanation and code layout.

## Stability policy

Treat schemas, file placement, generated assembly, and automation entry points
as reviewed interfaces. Repository JSON rejects duplicate keys and nonstandard
numeric constants. YAML requires unique keys and integer schema versions.
Book, contents, and proof metadata require string field names. YAML anchors and
aliases are accepted. Write each field explicitly in place of merge keys.

### Multi-platform toolchain images

`config/toolchain.env` supplies generated installation inputs under
`.devcontainer/generated/`. Register image inputs in `config/image-build.json`.
The separate TeX Live stage can be reused across unrelated tool updates. Follow
[image operations](maintainer-guide.md#multi-platform-toolchain-images) for
publication and pinning.

### CI reuse ownership

`build.yml` owns source and affected-book CI. `scripts/ci/verified_build.py` owns
verified PDF reuse, and `scripts/ci/github_artifacts.py` owns artifact transport
and provenance. See the [reuse procedure](maintainer-guide.md#ci-caches-and-verified-pdf-reuse).

## Repository automation modules

`scripts/ashaiy` is the public CLI. Python modules use absolute `scripts.*`
imports, and entry-point adapters add the checkout to the import path when
needed. Keep entry points with their implementation. Keep the top-level
`scripts/ashaiy` and image-installed `scripts/ashaiy_launcher.sh` paths stable.

| Package | Responsibility |
|---|---|
| `cli/` | Argument parsing and stage ordering |
| `books/` | Registry, contents, assembly, and scaffolding |
| `latex/` | TeX parsing, formatting, builds, labels, and logs |
| `lean/` | Aggregation, proof links, and declaration audits |
| `site/` | Site generation, rendering, and PDF staging |
| `release/` | Release preparation, packaging, and snapshot publication |
| `ci/` | Change impact, build fingerprints, and verified artifacts |
| `toolchain/` | Environment, containers, and image operations |
| `repository/` | Configuration, source checks, formatting, and cleanup |

Tests mirror these packages. Use a second level where it identifies an
established responsibility, such as `repository/checks/` and
`toolchain/images/`. Keep both source and PDF baselines in `ci/impact_plan.py`
and file roles in `repository/path_policy.py`. Snapshot preparation and Git
publication live separately in `release/snapshot_state.py` and
`release/publish_snapshot.sh`. See the [test guide](../tests/README.md).
