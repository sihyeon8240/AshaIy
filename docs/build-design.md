# Automation design decisions

[Architecture](architecture.md) owns file boundaries, the
[developer workflow](developer-workflow.md) owns commands, and the
[maintainer guide](maintainer-guide.md) owns publication and recovery.
This guide records decisions and the evidence needed to reconsider them.

## Patterns and responsibilities

| Decision | Reason | Reconsider when |
| --- | --- | --- |
| Ordered manifests generate assembly and configuration | Books add data instead of dispatcher branches; drift is checked | Metadata planning becomes a measured bottleneck |
| Python facade, functional validation and explicit side effects | Specialist tools retain builds/proofs; plans can be inspected before writes | Another implementation demonstrates material end-to-end gains |
| Small stages and adapters | Ordering, selection and failures are explicit | Persistent/distributed execution needs durable requests and input identity |
| Invocation-scoped source reuse | Shared inputs are read once without stale process-wide success state | Measurements justify a stronger snapshot model |
| Bounded workers with process-group cancellation | Concurrency and descendant lifetime stay controlled | A replacement preserves lifecycle guarantees and improves real workloads |
| Temporary test logs and bounded queued work | Completed output does not grow parent memory with total logs | Different consumers need streaming output values |
| Strict YAML plus semantic domain validation | Native parsing is fast; schemas alone cannot express all repository contracts | A replacement preserves duplicate/merge rules and source edits |
| Conservative dependency analysis | Unknown and newly present optional inputs remain safe | A more precise model covers absence and fallback semantics |
| Separate incremental caches and verified artifacts | Input/cache identity is not proof of successful validation | A remote result cache has complete input, environment and provenance contracts |

Keep adapters small and let consumers project their own formats. Reconsider a
compiled launcher or distributed execution when measurements show a material
gain that offsets the added toolchain and lifecycle requirements.

## Content-addressed builds and atomicity

Incremental keys bind committed paths, modes and Git objects. Generated
`book.tex` projects publication metadata without invalidating every book for an
unrelated registry record. Dirty local builds still use latexmk; committed keys
do not describe uncommitted inputs. Verified reuse separately binds the full
source tree, immutable image, environment, run/attempt and output checksums.
Unknown TeX inputs select conservatively; old recorder traces are supplementary.

PDF jobs use their own image so Lean and browser updates can leave the TeX
runtime unchanged. The PDF tag projects the declared PDF stages and inputs.
Unknown stage dependencies use the full input transcript.

Source updates use [observed-byte checks, file-level replacement, and rollback](architecture.md#configuration-consumer-boundaries).
If readers require whole-directory coherence, compare immutable generations
and an atomic reference switch, with each reader pinning one generation.

## Reproducible measurements

Run in the pinned development image:

```sh
python3 scripts/repository/benchmark.py
python3 scripts/repository/benchmark.py --include-checks --repeats 3
```

The harness builds disposable 3/10/30/60-book repositories with 100 sections per
book and exercises real planning, macro and site generators. It also measures
64MiB of process output with file spooling. Optional checks compare one/four test
workers and isolated cold/warm formatter caches. Reports and logs go under
ignored `build/benchmarks/`; `--output` selects another location.

Reports record revision, dirty state, interpreter/platform, wall/CPU time and
20ms sampled process-tree RSS. RSS can double-count shared pages and miss short
peaks. Synthetic manifests do not predict compilation of large textbooks. Cold
formatter caches do not imply cold filesystem caches. Reproduce old published
comparisons from their source revision; historical local-only experiments are
supporting evidence, not a current performance contract.

Use [workflow measurements](maintainer-guide.md#workflow-cost-and-dependency-reports)
for provisioning, image transport, artifact sizes, and cache usage. Compare
repeated runs by change category. Installed image, directory, and compressed
archive sizes measure different things.

## Scaling CI from measurements

Keep one book per job until a complete successful run selects at least 20 books
and measured preparation plus image handling accounts for at least 30% of the
measured job time. Then compare groups of 2–4 books per job. Adoption requires
at least 20% less runner time with at most 5% worse overall wall time, preserving
book failures, artifact identity, cancellation and verified provenance.

Book phase reports start after checkout and contain nested stages; do not sum
nested durations. The workflow collector includes all job timestamps and reports
observed runner seconds separately from elapsed time and billing. Start delay
includes dependency waits, not just runner queueing.

Full-history source checkouts use `blob:none` filtering so ancestry and tags
remain available without downloading every historical PDF blob. Snapshot
checkout still needs current PDFs. Monitor history, cache churn and artifact
bytes before moving snapshots to another store or changing retention. Candidate
PDF bundles are currently downloaded per book; compare book-specific artifacts
or aggregation only when transfer costs justify their added orchestration.
Manual deployment retries remain available, including after unrelated pushes.

## Optional authoring and accessibility features

Keep macro declarations as the shared source for TeX packages and formatter
signatures. Add chapter/section scaffolding only after recurring authoring errors
justify it; preserve one source per logical section, stable labels and absent
local-only presentation assets. Do not create empty Lean topics automatically.

[Displayed-code source links](formalization.md#displayed-code-correspondence)
can catch fragment drift. Reconsider site search or filtering as the catalog
grows. Treat PDF tagging as a separate experiment and review reading order,
mathematical semantics, and assistive-technology behavior before making
accessibility claims.

Run the optional structural tagging experiment with:

```sh
python3 scripts/latex/tagging_probe.py --install-missing
```

The probe installs additional packages under `build/tagging-texmf/` from the
pinned TeX archive. Inspect the specimen, strict log, and tagging warnings
under `build/tagging-probe/`, including any reported MathML limitations.
Evaluate typography changes with the shared checks and an assistive-technology
review.
