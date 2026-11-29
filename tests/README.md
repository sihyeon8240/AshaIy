# Repository tests

Run `ashaiy test` in the pinned development image. Use `--jobs N` to set the
worker limit or `--jobs 1` for a serial run. Failures retain their output and
exit status, and skips are reported in the summary.

For a focused run, keep the checkout as unittest's top-level directory:

```sh
python3 -m unittest discover -t . -s tests/cli -p 'test_build_commands.py' -v
```

## Writing fixtures

Tests mirror the functional packages under `scripts/`. Keep package
`__init__.py` files, use absolute `tests.*` imports, and use `support/fixtures.py`
to build valid inputs. Keep malformed records and expected results explicit.
LaTeX specimens live in `fixtures/`.

Test observable contracts such as manifest validation, generated assembly,
build selection, proof correspondence, source preservation, and publication.
Use focused parser regressions for silent corruption risks. For editor and site
changes, exercise generated output and rendered behavior. Shell syntax and
workflow validation use the existing source checks and actionlint.

Register cleanup immediately and give each test its own temporary job summary
if it writes one. Start long-lived processes in their own process groups,
bound waits, and stop those groups before removing their temporary directories.
`support/workflows.py` evaluates workflow expressions used by tests.

`tests/repository/test_properties.py` exercises parsing, source positions,
versions, and manifest normalization with Hypothesis. Inspect minimized failures
under `.cache/hypothesis/` and keep fixed examples for known regressions.

## Coverage

Run `ashaiy test --coverage` and open `.cache/coverage/html/index.html` inside
the container. The report includes statement and branch coverage for checkout
`scripts/`, including Python subprocesses. In a Dev Container, use `docker cp`
to export the HTML report from the cache volume when needed. Use coverage to
find gaps and judge the assertions separately.

## Tool-dependent checks

Lean audits and LaTeX rendering fixtures skip when their required tools are
absent. CI sets `REQUIRE_TEX_TESTS=1` for `test_code_fonts.py` to require its
rendering tools.

Run `ashaiy site test` to require Jekyll, Chromium, and Playwright.
The site fixtures check rendered HTML, PDF links, and responsive behavior at
multiple viewport and text sizes. With `ashaiy test`, missing site tools can
produce skips. Browser failures retain `build/test-results/site-layout-trace.zip`.
Open the trace with `python3 -m playwright show-trace <path>`.
