# Maintainer guide

This guide owns review, publication, and recovery. Use
[architecture](architecture.md) for file ownership,
[the developer workflow](developer-workflow.md) for release preparation, and
[book registry and site guide](site-metadata.md) for metadata and local previews.

## Pull-request checklist

- Review the scope, commit boundaries, and required checks in
  [Contributing](CONTRIBUTING.md#pull-requests).
- Check generated files against the [storage policy](architecture.md#generated-files-and-local-outputs).
- For mathematical and AI-assisted edits, verify the mathematics, references,
  provenance, and rights. Confirm the PR reports warnings and unavailable checks.

## Release checklist

1. Review the version, flags, generated assembly, and PR PDF after
   [release preparation](developer-workflow.md#releases).
2. Merge the reviewed preparation. Successful main CI authorizes publication.
3. Confirm the published PDF and `SHA256SUMS` and verify that the annotated tag
   points to the validated main commit. For a failure, use the
   [original run's recovery procedure](#recovering-an-interrupted-release).

## Release publication

`build.yml` plans releases against the PR base or the main push's `before`
commit. The plan lists requested books, versions, and tags in its summary and
adds each target to the PDF matrix. An existing tag or a failed lookup blocks
the plan. Manual **Build textbooks** dispatches refresh development PDFs.

After the source, Lean, formatting, and strict PDF gates pass, `release.yml`
publishes from the original run's `<slug>-release` artifact, retained for 90
days. Its PDF, `SHA256SUMS`, and `release-build.json` bind the bytes to the book,
version, source commit, run, and attempt. Publication creates the annotated
`<slug>-v<version>` tag, uploads and verifies draft assets, then publishes.
A version with a prerelease suffix is marked as a prerelease. Publication
preserves registry `status`. Each book's release is independent of Pages and
is published without the repository's `Latest` designation.

### Recovering an interrupted release

- Use **Re-run failed jobs** on the original main **Build textbooks** run, or
  dispatch **Retry original textbook release** (`release-retry.yml`) on main
  with `source_run_id`, `book`, and the original `version` without a `v` prefix.
  Recovery checks the original source, artifact identity, and the gates of the
  attempt recorded in the package, then publishes its retained bytes without
  rebuilding. A new **Build textbooks** dispatch does not recover old releases.
- If publication failed after packaging, retain the original `<slug>-release`
  artifact. Avoid rerunning successful build jobs: a rebuilt PDF can differ in
  bytes, and an existing immutable artifact must not be replaced.
- Re-enabling a previously published book does not reset its release history.
  Choose a higher version if its current version already has a tag.
- An existing tag must be annotated and point to the validated commit. Every
  attempt must successfully push it without force before accessing the release.
  Resolve remote failures before retrying. Existing draft assets must match the
  package byte for byte; only missing assets are uploaded.
- Retries verify public assets against the original package without changing the
  release. Matching assets complete safely after a lost connection; missing or
  different assets fail verification.
- If a retained package has expired or conflicting bytes cannot be recovered,
  leave the draft unpublished and prepare a reviewed higher version. Never move
  an existing tag or overwrite public assets to force recovery.
- Publication and retries queue per book and retain all waiting versions. Later
  main commits do not suppress earlier releases or backfill failed ones.
  Recover cancelled or failed runs explicitly.

## Site publication checklist

1. In **Settings → Pages → Build and deployment**, select **GitHub Actions**.
   Ensure any environment branch restrictions allow `main` and preserve
   required reviews.
2. Merge reviewed changes or dispatch **Build textbooks** on main to bootstrap
   `generated-pdfs`. **Deploy static site** requires a complete snapshot.
3. Open the deployment URL and check the index, a book detail page, and its
   PDF read and download links.

For a deployment retry, dispatch **Deploy static site** on main. It renders
the current snapshot's recorded source. To publish newer source or regenerate
missing or expired PDF artifacts, dispatch **Build textbooks** instead.
Changes to the Pages workflow can advance the site source without rebuilding
PDFs. Deployment checks for a superseding snapshot before rendering and again
before deployment. The Pages build verifies links and PDF bytes before upload.

If snapshot publication fails:

- Start again from the remote snapshot. Missing or expired artifacts preserve
  `.source-sha`. Use **Build textbooks** for fresh artifacts.
- After failed staging recovery, use the reported worktree and restore
  `.pdf-staging-*/previous/` as its `pdf/`. Inspect retained staging after an
  abrupt termination. Retry publication from the remote snapshot.
- A missing remote branch permits bootstrap only after an explicit absent-branch
  response. Resolve lookup or transport failures before retrying. A concurrent
  update requires fetching the new snapshot and retrying.
- If deployment fails, inspect Pages setup, environment approval, and the
  failing ref. The source revision supplies the pinned development image.
  Restore access or repair the ref before retrying.

## Drift detection

Use `ashaiy check source` for structural validation, `ashaiy report` for repository
health, and `ashaiy doctor book --book <slug>` for advisory book inspections.
Review shared changes against every affected consumer and preserve public interfaces.

## CI caches and verified PDF reuse

Incremental cache hits still run the appropriate checks. The book assembly
projects publication metadata into PDF cache inputs. Keys also include the
book, platform, image digest, and committed shared build inputs. Fallback stays
within one book and image. Inspect the input policy with
`python3 scripts/ci/book_cache.py <slug> --format json`.

Lean dependency keys include the reachable Mathlib import set. After an exact
restore, `ashaiy lean prepare --prefer-existing` checks artifact traces offline.
Lean compilation still runs when selected. Successful main pushes save Lean
and PDF caches, and PRs restore them. Actions uses
`.github/requirements-ci.txt` for Python install and pip caching. PyYAML-only
jobs use it as a constraint and skip the full download cache.

CI prunes obsolete formatter cache entries with
`python3 scripts/latex/format_tex.py --check --prune-cache` before saving.
Stop concurrent formatters before pruning locally. See
[local cleanup](developer-workflow.md#cleaning-outputs-and-caches).

After a merge, affected PDF jobs look for a successful `build.yml` PR run or
an exact-pin dispatch for the merged PR head. A dispatch must match the PR
branch and specify `expected_sha`. Verified reuse requires matching Git trees,
immutable image index digest, platform, validation policy, canonical build
environment, run and attempt, and output checksums. The build environment
includes the fixed clock and search paths. See
[PDF build settings](developer-workflow.md#build-outputs).

The reuse job verifies GitHub's artifact digest and runs a fresh strict log
check before publishing the reused PDF for the current run. The same artifact
transport is used for image candidates and release retries. See
[transport and provenance checks](../scripts/ci/github_artifacts.py).

Verified artifacts expire after 14 days. Unavailable or ineligible artifacts
fall back to a normal cached build. Merge, squash, or rebase commits may have
different SHAs with identical trees. An unrelated tree change can trigger a
rebuild. Manual **Build textbooks** dispatches build all enabled books and
skip PR reuse. Update the relevant cache or verification policy version
when changing its semantics.

## Build measurements

Each book job retains `<slug>-build-metrics` for 30 days. `result.json` records
the run, attempt, job status, selected book count, cache and reuse outcomes,
and phase timing. `build-inputs.json` records committed inputs. Phases are
nested and should be read individually. Use workflow timing for checkout,
provisioning, and upstream jobs.

Download every selected book's metrics from one run and attempt, then run:

```sh
python3 scripts/ci/build_metrics.py assess build/downloaded-metrics/*/result.json
```

The evaluator requires a complete successful set of non-reused builds. If the
[grouping thresholds](build-design.md#scaling-ci-from-measurements) are met,
compare actual runner time and wall time in controlled grouped and ungrouped runs.

## Toolchain image operations

### Multi-platform toolchain images

`build.yml` calls `prepare-image.yml` to resolve or build immutable `dev` and
`pdf` indexes in `ghcr.io/sihyeon8240/ashaiy`. `config/container-image.txt` pins
the local development image. CI resolves images from the checkout's input tags.
Use the manual **Validate and publish toolchain image** recovery workflow to
validate an existing image. Use `refresh_cache` to refresh registry caches.

Book builds and PDF reuse use the PDF image. Formatting, browser checks, and
local development use the development image. Reuse of published PDFs is
AMD64-only. The [build design](build-design.md#content-addressed-builds-and-atomicity)
describes input identity.

#### Validating an image PR

1. Check that both native runners are available, `ubuntu-26.04` for AMD64 and
   `ubuntu-26.04-arm` for ARM64. Both platforms strictly build the checked books
   and verify the toolchain. ARM64 also runs the Lean-code font and site browser
   fixtures that run in the ordinary AMD64 jobs. Image-pipeline PRs validate
   published images when applicable.
2. Formatting and PDF jobs verify run-local AMD64 candidate identity before use.
   Candidate PDFs can be reused in the same run and attempt with matching source,
   image, policy, and checksums plus a fresh strict log check. Invalid or missing
   PDFs fall back to a build. Candidate artifacts expire after 14 days.
3. Wait for the pin commit and its final consumer CI before merging.

#### Publication and pinning

PR jobs have read access. After successful CI for an open same-repository PR
targeting main, `pin-pr-image.yml` uses trusted main code to verify and promote
the current head's development candidate. Bring fork image changes into a
same-repository PR for promotion. Promotion validates source, both architecture
artifacts, and run provenance before publication. A moved head or changed
merge tree requires fresh CI.

The publisher commits only `config/container-image.txt` and
`.devcontainer/devcontainer.json` to the PR branch. It protects concurrent
edits with an exact-head push lease and dispatches **Build textbooks** with
the pin commit as `expected_sha`. If the dispatch fails, run it manually on the
PR branch using that SHA. Final consumer CI prepares both image targets and
uses run-local artifacts when a target is missing. Ordinary textbook PRs do
not publish images or update pins.

`config/image-build.json` owns the hash inputs and platform order. Preserve
the tag transcript format across changes to the PR validator and the trusted
publisher. Register immutable base and external image digests and literal
repository `COPY` inputs with explicit modes. Review the policy version when
hashing or validation semantics change.

Only development images receive PR pin promotion and mutable `latest` aliases.
PDF tags project the `texlive` and `pdf` stages and their declared inputs.
Unknown stage dependencies use the complete input transcript. Consumers
pull the tested digest. Apt resolution and wheel artifact bytes can vary
between independent builds, even with reviewed Python versions pinned.

Treat registry lookup failures as errors. Publish the final index only after
both Linux architectures pass their smoke tests. Publication rechecks the
registry under its content-tag lock and preserves existing indexes.
A partial failure can leave temporary architecture tags.

#### Recovery and registry access

Main bootstraps its image automatically, even for a private package. Publication
reports the digest, platforms, local-pin drift, and anonymous index access in the
job summary. Only the current main commit advances `latest` and its source-SHA
alias, including when reusing a previously published PR image. A new publication
does not directly change the local pin on main. Main and
same-repository PRs need package-read access; existing GHCR packages must grant
this repository Actions access. Public repository visibility does not make its
package public. Fork PRs and anonymous local pulls require a public package.

For missing images or a repository move:

1. Dispatch **Validate and publish toolchain image** (`build-image.yml`) on main.
   The publisher needs package-write access; denied registry lookups remain errors.
2. Make the GHCR package public if anonymous pulls are needed.
3. Inspect the published index with
   `docker buildx imagetools inspect ghcr.io/sihyeon8240/ashaiy:latest`.
   Verify anonymous access when required, then run
   `ashaiy image pin --digest <sha256>` on a development branch and submit the
   synchronized pin in a PR. Do not copy an unverified digest from another registry.
4. Run consumer CI. Its image resolution does not depend on updating the local pin.

For an open PR, rerun its CI to retry promotion. If it merged before pinning,
prepare the recovered pin in a later development PR. `build-image.yml` publishes
only on main and does not update main directly or create follow-up PRs.

Keep default workflow token permissions read-only; workflows declare their own
writes. There are no automatic approval or merge steps. Use GitHub's
**Automatically delete head branches** setting for merged PRs.
Changed-path and source/PDF baseline ownership is documented in
[architecture](architecture.md#repository-automation-modules); source selection
can omit Lean setup for non-Lean changes while keeping other checks enabled.

### Toolchain updates

Review manually managed toolchain pins monthly and when advisories or
end-of-support notices apply. Dependabot covers Actions and Docker and skips
the Python base image. Coordinate Python version or base-image changes in
`config/toolchain.env` and `.devcontainer/Dockerfile`. Check wheel availability
for new Python versions. Update both architecture checksums when changing
binary tool versions.

Set the top-level pins in `config/toolchain.env` before updating dependencies.

- For Python, run `python3 scripts/toolchain/dependencies.py --refresh-python` to
  update `config/python-dependencies.txt`, then `ashaiy config generate` to
  update `.github/requirements-ci.txt`.
- For Ruby, run `ashaiy config generate`, then
  `bundle lock --gemfile .devcontainer/generated/Gemfile --lockfile config/Gemfile.lock`.
  Review both Linux architectures in the lock.

Review the resolved versions. Builds use binary Python wheels and the frozen
Ruby lock. Verify with `ashaiy config check` and the
[complete validation suites](CONTRIBUTING.md#validation-by-change-category)
in the rebuilt development image.

Both image targets use the TeX Live inputs in `config/texlive.profile` and
`config/texlive-packages.txt`. To build the PDF target locally, use
`IMAGE_TARGET=pdf IMAGE=ashaiy-pdf:local ./scripts/toolchain/images/build_image.sh`.
For Lean updates, use the [dependency procedure](formalization.md#dependency-updates).
Configuration generation rotates the Lean cache volume. Initialize it with
`ashaiy lean prepare` before verification.

## Workflow cost and dependency reports

Run the reproducible local harness in [build design](build-design.md#reproducible-measurements).
Collect complete hosted runs with an authenticated read-only GitHub CLI:

```sh
python3 scripts/ci/workflow_metrics.py --repository sihyeon8240/AshaIy --run-id <id> <id>
python3 scripts/toolchain/dependencies.py
```

The workflow report distinguishes observed runner seconds, wall time, queue
information, retained artifacts, and cache usage. Group repeated runs by
change category before changing grouping or retention. The dependency report
records upstream releases and unavailable lookups. The monthly
**Report toolchain updates** workflow retains that report for review.

Each image records installed package versions in
`/usr/local/share/ashaiy/inventory.json`. Compare the per-target and
per-architecture inventories retained by image CI when evaluating an update.
