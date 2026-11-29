# Book registry and site

This guide owns registry field semantics, generated pages, and local site
previews. The [maintainer guide](maintainer-guide.md#site-publication-checklist)
owns remote publication and recovery.

## Registry fields

[`config/books.yml`](../config/books.yml) owns book metadata and automation flags.
The [editor schema](../config/schemas/books.schema.json) describes field shapes;
`scripts/books/book_manifest.py` enforces semantic constraints and uniqueness.

| Fields | Requirement and meaning |
|---|---|
| `slug`, `title` | Required stable lowercase hyphenated identifier and nonempty single-line title. Slugs are unique. |
| `version` | Required directly or through `defaults`; semantic version, such as `0.1.0` or `0.2.0-rc.1`. |
| `status` | Required directly or through `defaults`; one of the statuses below. |
| `order` | Required integer display order; equal orders sort by slug. |
| `author` | Required nonempty single-line name, directly or through `defaults`. |
| `build`, `check`, `release`, `site` | Required booleans, directly or through `defaults`; select bulk builds, full checks, releases, and site publication. |
| `label_prefix` | Optional unique lowercase alphanumeric prefix beginning with a letter; defaults to the slug's initials. Set it explicitly to keep labels stable. |
| `lean_module` | Optional unique UpperCamelCase name; required before adding Lean sources. |

The root uses `schema_version: 1` and a `books` list. `defaults` may contain only
`author`, `version`, `status`, and the four boolean flags; each book's explicit values override them.
Unknown fields are errors. After metadata edits, run `ashaiy config generate`,
`ashaiy config check`, and `ashaiy contents generate --book <slug>`; refresh site pages when
needed as described below.

The shared copyright page displays the registered `version`, so a downloaded PDF
retains its edition identity independently of its filename. Book-local cover
overrides control their own presentation.

Registry `title` and `author` are plain text. LaTeX generation escapes their
special characters; site generation renders them as text. Chapter and section
titles are LaTeX: balance braces and write `\%` for a literal percent sign.

`ashaiy book build --book <slug>` builds a registered book regardless of its `build`
flag. For release eligibility and version changes, follow
[release preparation](developer-workflow.md#releases).

Statuses describe publication state:

- `draft`: actively being written and not an official distribution
- `review`: planned material is largely present and under review
- `published`: an official versioned PDF is public
- `archived`: no longer actively maintained

A published book may continue to evolve. Status is descriptive; automation
participation is controlled separately by the boolean flags.

## Generated site pages

`ashaiy site generate` writes ignored `site/_data/books.json` and
`site/books/<slug>.html` pages. JSON owns the projected metadata and the HTML
files route each slug to its Jekyll layout. The index and detail pages use the
same data. Lean [coverage](formalization.md#scope-and-coverage) is rounded to one
decimal place, with zero coverage when the book has no theorem-like environments.

`ashaiy site check` rejects missing and stale outputs without writing. With
`--book <slug>`, both commands select one site-enabled page and retain all
site-enabled books in the shared JSON. An unscoped check also rejects orphaned
pages. Generate before checking in a fresh checkout.

A site-enabled book must also have `build: true`. Enabling `site` schedules a
PDF build even if its sources are unchanged. Disabling it removes the snapshot
PDF without rebuilding it. Published pages use `pdf/<slug>.pdf` from the
`generated-pdfs` snapshot. See the
[publication checklist](maintainer-guide.md#site-publication-checklist).

## PDF snapshot URLs

Pages sets `SITE_SNAPSHOT_SHA` to the immutable PDF snapshot commit. The generator
records it as `snapshot_revision`, and the shared PDF URL include uses that query
value for cards, previews, direct reading, fallback links, and downloads. Rebuilding
the same source with different PDF bytes creates a new snapshot commit and URL.
The separate `source_revision` field records the source checkout that produced
the snapshot; Jekyll's build revision uses that source commit as well.

Local generation falls back to the source checkout's commit when no deployment
snapshot is supplied. Source exports without Git metadata use unversioned URLs.
Uncommitted local PDF changes do not change the revision; disable browser caching
when previewing such changes locally.

## Refreshing local pages

For a generated-data check after editing metadata, theorem sources, or proof
indexes, run `ashaiy site generate` and `ashaiy site check`. `ashaiy check source`
generates and checks the site data and page files in a temporary directory.
Use `ashaiy site test` for Jekyll rendering and browser validation.

### Local preview

Run inside the development container:

```sh
ashaiy book build
ashaiy site serve
```

`ashaiy site serve` renders the site from existing site-enabled PDFs and serves
it at `http://localhost:4000`. `ashaiy site build` only renders it. Both regenerate
the site data and validate the preview before replacing `build/site-preview/`.
Build missing or changed PDFs first. Rerun the preview after edits.

In VS Code, use **Tasks: Run Task** → **ashaiy site serve** and open the preview
from the Ports panel. Stop it with **Tasks: Terminate Task**. For a different
port, use `ashaiy site serve --port <port>` in the terminal and forward that port.

## Rendered validation

Run `ashaiy site test` with Jekyll, Chromium, and Playwright installed. The
fixtures supply their own inputs. See the [test guide](../tests/README.md) for
tool-dependent skips and failure traces. Review changed pages and PDF links in
the actual preview when they are affected.
