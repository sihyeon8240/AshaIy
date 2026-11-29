# Developer workflow

Use this guide for everyday commands. [Architecture](architecture.md) owns file
and configuration boundaries; [Contributing](CONTRIBUTING.md#validation-by-change-category)
owns required checks; the [maintainer guide](maintainer-guide.md) owns publication
and recovery.

## Common tasks

| Task | Command inside the container |
| --- | --- |
| Verify setup | `ashaiy doctor env` |
| Build and strictly check one book | `ashaiy book build --book <slug> --check --strict` |
| Check repository structure | `ashaiy check source` |
| Run automation tests | `ashaiy test` |
| Check formatting | `ashaiy format all --check` |
| Check Lean proofs and linked displays | `ashaiy lean check` |
| Refresh shared theorem declarations and policies | `ashaiy theorems generate` |
| Refresh generated sources | `ashaiy generated generate` |
| Refresh canonical configuration consumers | `ashaiy config generate` |
| Preview the site | `ashaiy site serve` |

Choose pre-review checks from the [validation matrix](CONTRIBUTING.md#validation-by-change-category).
Use the [editor guide](editors.md) for VS Code and terminal-based editing.

## Development environment

Start with the [container quick start](../README.md#quick-start).
`config/toolchain.env` pins tool versions and `config/container-image.txt` pins
the development image. The environment check verifies the pinned tools and
native executable architectures.

Before the first Lean check in a new cache volume, and after dependency updates
or cache cleanup, run:

```sh
ashaiy lean prepare
ashaiy doctor env
ashaiy lean check
```

Preparation downloads the reachable Mathlib import closure using the pinned
Lake manifest. `--prefer-existing` first checks local artifact traces and
downloads missing or stale inputs. See
[switching container architectures](#switching-container-architectures).

After editing canonical configuration, run `ashaiy config generate` and
`ashaiy config check` and commit the synchronized consumers.

## Daily development workflow

### Working branches

Keep local `main` aligned with `origin/main` through fast-forward updates.
Never commit or push directly to `main`. Create `local-work` from synchronized
`main` and accumulate focused, independently revertible commits for one manageable
batch PR. Use separate branches and PRs for large, risky, or independently
deferrable work.

Validate the combined batch; the owner reviews and merges it. After merging,
fast-forward `main` and recreate `local-work`. Confirm all old work was merged
or preserved before removing the branch. Start fresh after a squash merge so
merged history does not enter the next PR.

### Build outputs

CLI output lives in ignored `build/<slug>/`; LaTeX Workshop uses ignored
`vscode-build/`. Both use the shared LuaLaTeX configuration and TeX search paths.
Successful PDFs remain for incremental builds; compiler failure or interruption
removes that build's PDF. Log checks run even for incremental builds.

PDF builds fix `SOURCE_DATE_EPOCH` to midnight UTC on the pinned
`TEXLIVE_ARCHIVE_DATE`, with `FORCE_SOURCE_DATE=1`, `TZ=UTC`, and
`LC_ALL=C.UTF-8`. This also fixes TeX's current date; update the toolchain date
deliberately rather than relying on the runner's clock. A local
`SOURCE_DATE_EPOCH` override remains supported. Existing local TeX search-path
overrides and explicit shell escape remain supported.

Each successful build records `<document>.build-environment.json` beside its PDF.
Changing the recorded clock, search paths, or shell-escape setting forces
`latexmk -g`; unchanged environments retain ordinary incremental checks.
Failed or interrupted builds cannot mark the new environment successful.
The record describes explicit settings, not every possible external TeX input
or executable; it does not make a local build hermetic.
Compiler writes and failure cleanup for the same output directory hold its
`.build.lock`; different textbooks can still build concurrently. Do not clean
outputs while a build or source update is running.

`--check` checks references, citations, and other supported diagnostics;
`--strict` additionally rejects overfull boxes and requires `--check`.
Shell escape is opt-in through `--shell-escape` or the corresponding Workshop recipe.

### Inspecting change impact

```sh
ashaiy plan \
  --source-base <event-base-sha> \
  --pdf-base <snapshot-source-sha>
```

Use the PR/event base for source checks and the last PDF snapshot's `.source-sha`
for cumulative PDF planning. The command does not fetch the snapshot. Missing or
invalid bases conservatively select checks/builds; an empty valid diff selects
none unless `--release-book <slug>` requests a build-eligible target.

The JSON explains selection and reports `working_tree_dirty`. Diffs cover
committed changes through HEAD, while metadata comes from the checkout; use a
clean tree for a CI-equivalent plan. Planning neither runs checks nor determines
release eligibility. See [automation ownership](architecture.md#repository-automation-modules).

## CLI command interface

Run `ashaiy` from any checkout subdirectory inside the container. The image
launcher runs the code in the mounted checkout. Use `ashaiy --help` and
subcommand `--help` for options.

`--book` accepts a slug, `label_prefix`, or unique slug prefix. Exact slugs
take precedence. With no `--book`, selection depends on the command.

| Operation | Book selection |
|---|---|
| `book build` | `build: true` |
| `book build --check` and `check all` | `check: true` |
| Contents and Lean aggregation generation | All registered books |
| Site generation | `site: true` |

`generated generate` updates theorems, macros, Lean aggregation, contents, and
site data in that order. A failure can leave earlier outputs updated.
`generated check` checks outputs in the same order. `--book` still includes shared
theorems and macros and the Lean root. For a site-disabled book it skips the site
step. Explicit `site generate --book` requires a site-enabled book.

`check all` runs source and format checks alongside Lean, prints those groups
in order, and builds PDFs after both pass. `--jobs 1` runs serially. The
default worker budget is at most four, bounded by available CPU count. Lean
retains Lake's own scheduling. For bulk PDF builds `--jobs` overrides
`BOOK_BUILD_JOBS`. Parallel book builds prepare Biber's shared cache first
and report output by book.

## Terminal containers

On the host, install the Dev Container CLI through **Dev Containers: Install
devcontainer CLI** or `npm install -g @devcontainers/cli` with a supported Node.js
installation. Use `DEVCONTAINER=/path/to/devcontainer` for an executable outside
`PATH`. Then run:

```sh
./scripts/toolchain/run_container.sh
CMD='ashaiy book build --book linear-algebra --check --strict' \
  ./scripts/toolchain/run_container.sh
./scripts/toolchain/images/build_image.sh
IMAGE=ashaiy-toolchain:local CMD='ashaiy test' \
  ./scripts/toolchain/run_container.sh
```

The runner uses the shared Dev Container configuration and reuses matching
containers, including stopped ones. New containers run `ashaiy doctor env`.
The checkout normally mounts at `/workspaces/<checkout-name>` and tools use
`ASHAIY_ROOT`. The current image uses root, with Git and editor files written
as root on a Linux host. Exiting a shell leaves the container available. Use the
printed `docker stop <id>` command when it is unused.

Keep `CMD` quoted for Bash execution inside the container. Preparation logs go
to stderr, and the command returns its exit status. `ashaiy image run --command
'...'` provides the same interface.

`IMAGE` or `ashaiy image run --image <ref>` selects an isolated persistent profile.
The runner distinguishes rebuilt local tags by image identity. The reviewed pin
and default profile remain available. See the [storage policy](architecture.md#generated-files-and-local-outputs)
for caches and host paths. New named volumes start empty, with any old host
caches preserved under the mounts. If the runner reports an outdated image or
mount, save needed home files and rebuild or use an isolated profile. Migrate
only needed files from the legacy terminal home.

Docker needs local access to the checkout. Check Git author and credentials in
a standalone terminal. Use `gh auth login` inside the container for independent
HTTPS access. Using the host SSH agent requires a host-specific mount.

The container's preview port 4000 is published on host loopback. The runner
prints the host URL. `ashaiy site serve` uses `ASHAIY_SITE_HOST=0.0.0.0` inside
the container and defaults to `127.0.0.1` on the host. `--host` overrides the bind
address. Set `ASHAIY_PREVIEW_PORT=4001` before container creation to choose a
host port, or use `0` to let Docker allocate one. Port bindings are fixed when
a container is created.

`build_image.sh` builds the host architecture and tags it
`ashaiy-toolchain:local` by default. Follow the
[publication procedure](maintainer-guide.md#multi-platform-toolchain-images)
to update the reviewed pin.

### Switching container architectures

After moving between AMD64 and ARM64, run `ashaiy doctor env` to report foreign
Python, Lean, or Lake executables. Run `ashaiy lean prepare` to repair the
supported Mathlib `cache`, Batteries `runLinter`, and ImportGraph `graph` targets,
including binaries restored from downloaded dependencies.

For another reported Lake executable, rebuild just that target inside `lean/`
with `lake --no-cache build @<package>/<executable>`. If a stale trace prevents
rebuilding, remove the reported executable and its adjacent `.trace` and retry.
If Elan selects a foreign toolchain, reinstall the pinned version for the
current architecture. Retain `.cache/mathlib/` and unrelated caches.

## Cleaning outputs and caches

| Command | Removes |
|---|---|
| `ashaiy clean source` | Source-tree auxiliary files, formatter logs, editor backups, and interrupted writes |
| `ashaiy clean build` | CLI and Workshop build output |
| `ashaiy clean cache --scope <scope>` | The selected repository-local cache |
| `ashaiy clean cache --scope py --stale` | Bytecode for vanished temporary directories |

Cache scopes are `tex` (`.cache/latexindent/`), `ruff`, `py` (`.cache/python/`),
`mathlib`, `lake` (`lean/.lake/`), `coverage`, `hypothesis`, and `all`. The names
`ruff`, `mathlib`, `coverage`, and `hypothesis` match subdirectories of `.cache/`.
`hypothesis` also includes `.hypothesis/`.

Run cleanup after the affected tools stop. Cache cleanup preserves overrides,
unknown cache directories, container homes, and mounted cache roots. It rejects
symlinks at cache roots and their immediate parents. Use `--dry-run` with
`--stale` to inspect the default Python cache before pruning stale bytecode.

The CLI and container set cache paths. For direct host commands, set
`PYTHONPYCACHEPREFIX="$PWD/.cache/python"` and
`MATHLIB_CACHE_DIR="$PWD/.cache/mathlib"` before starting Python or Lake.
`FORMAT_TEX_CACHE_DIR` and `RUFF_CACHE_DIR` override formatter defaults.

## Formatting

```sh
ashaiy format tex
ashaiy format py --check
ashaiy format sh --file scripts/latex/build_book.sh
ashaiy format all --check
```

Use `--check` to report drift. `all` runs TeX, Python, shell, and tracked text
newline checks in order and stops at the first failure. Review formatter diffs
before committing. `--file <path>` takes one existing, nonignored checkout source
of the selected language, including an untracked draft. Paths are relative to
the caller. Save editor buffers first.

| Scope | Policy |
|---|---|
| `tex` | Tracked `.tex` and `.sty` files, `config/latexindent.yaml`, two-space indentation, and 120-column prose wrapping |
| `py` | `scripts/` and `tests/` with `config/pyproject.toml` |
| `sh` | Bash formatting for scripts using `.editorconfig` |

TeX formatting accepts `--jobs N` for cache misses. Generate changed macro
and theorem manifests first. The formatter preserves manual breaks, relative
Lean indentation, and literal code. Long tokens may exceed the wrapping target.
Review TeX parsing and normalization in the [writing guide](writing-guide.md#braces-in-command-arguments-and-scripts).
See [editor support](editors.md) for format-on-save settings.

Keep one final LF in text files and preserve intentional Markdown hard breaks.
Choose review checks from the [validation matrix](CONTRIBUTING.md#validation-by-change-category).

## Project logo

`common/styles/logo.sty` defines the copyright-page wordmark. After editing it,
regenerate the website's outlined SVG from the repository root:

```sh
mkdir -p build/logo
TEXINPUTS=.:common/styles//: lualatex -interaction=nonstopmode -halt-on-error \
  -output-directory=build/logo common/templates/artwork.tex
dvisvgm --pdf --no-fonts --exact-bbox --output=site/assets/ashaiy-logo.svg \
  build/logo/artwork.pdf
python3 scripts/repository/formatting/normalize_eof.py site/assets/ashaiy-logo.svg
```

Commit the sources and SVG; keep intermediate output under ignored `build/logo/`.
Review the covers and site header.

## CI and publication

The required CI gates are **Check sources** and **Verify textbook builds**.
Changes without Lean impact can skip Lean compilation while retaining proof-link
checks. Successful main runs maintain the PDF snapshot, and PRs validate the
affected books. See the [maintainer guide](maintainer-guide.md#site-publication-checklist)
for publication and recovery.

### Releases

On `local-work` or another development branch, run:

```sh
ashaiy book release --book mathematical-analysis --version 0.1.0
```

This sets the version, enables `release: true`, and regenerates book assembly,
preserving unrelated manifest edits. It requires `build: true` and rejects main
or detached HEAD. It does not commit, build, push, or tag.

Enabling releases permits the current version; an already enabled book requires
a higher semantic version, such as `--version 0.2.0`. A newly registered book
with `release: true` also requests publication. Ordinary content changes and
version changes with `release: false` do not publish.

Review and commit the preparation with the book changes and run the applicable
checks. Merging authorizes automatic publication after main CI passes, without
a second approval. See [release publication](maintainer-guide.md#release-publication)
for artifacts and failure recovery.
