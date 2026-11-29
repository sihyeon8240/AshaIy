# Documentation map

Start with the repository [quick start](../README.md#quick-start). Open the
guide for the task at hand.

| Task | Guide |
|---|---|
| Build, format, or clean a checkout | [Developer workflow](developer-workflow.md) |
| Set up an editor | [Editor support](editors.md) |
| Choose pre-review checks or prepare a contribution | [Contributing](CONTRIBUTING.md) |
| Edit a textbook or its contents | [Textbook writing](writing-guide.md) |
| Verify a result or link a proof | [Lean formalization](formalization.md) |
| Change shared theorem declarations | [Theorem environments](theorems.md) |
| Add or change a LaTeX macro | [LaTeX macros](macros.md) |
| Edit book metadata or preview the site | [Book registry and site](site-metadata.md) |
| Find a canonical input or generated output | [Repository architecture](architecture.md) |
| Publish or recover a build, release, or image | [Maintainer guide](maintainer-guide.md) |
| Review an automation tradeoff | [Automation design decisions](build-design.md) |

Book prerequisites live alongside the Lean sources under
`lean/Textbooks/<Book>/formalization.md`. See the
[current book policies](formalization.md#book-owned-prerequisite-boundaries).

The [test guide](../tests/README.md) covers focused runs, fixtures, and coverage.
[Agent instructions](../AGENTS.md) apply to automated contributors. PR and
PDF-snapshot templates live under `.github/`.

Verify book metadata and automation flags in
[the registry](../config/books.yml). Use `ashaiy --help` for the current
command interface and keep affected guides up to date.
