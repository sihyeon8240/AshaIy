# Editor support

Use the pinned container and `ashaiy` for builds, formatting, and validation.
See the [terminal setup](developer-workflow.md#terminal-containers) for editors
running on the host.

## VS Code

Reopen the checkout in its Dev Container. It installs LaTeX Workshop, Lean,
and YAML support. Add the recommended extensions to edit Python, shell scripts,
and workflows.

- **Run Build Task** builds the selected book. Use the strict build task for
  log validation and LaTeX Workshop for preview and SyncTeX.
- **Run Test Task** runs the Python suite. Test Explorer rediscovers changes
  under `tests/`. Use **Test: Refresh Tests** after changing a dependency
  outside that directory.
- **Run Task** offers Lean checks, generation, formatting, and the site preview.

LaTeX Workshop writes to `vscode-build/` and the CLI writes to `build/<slug>/`.
Open PDFs through Workshop or by path if Explorer hides ignored files.
Use the container interpreter. Pylance provides interactive diagnostics and
`ashaiy check source` runs the repository's ty checks.

Format on save with Ruff, the repository TeX wrapper, and shfmt. Keep Ruff fixes
and import organization enabled on explicit saves. The TeX wrapper uses the
original source path to select book-local macros and preserve Lean literals.
Problem matchers link Lean, TeX, and repository diagnostics to source files.

Search and Explorer use Git ignore rules. Keep **Use Exclude Settings and Ignore
Files** enabled in Search. The synchronized settings separately configure watcher
and Pylance exclusions, Workshop root candidates, and schema associations.
Run `ashaiy config generate` after changing their canonical inputs. See the
[configuration boundaries](architecture.md#configuration-consumer-boundaries).

## Other editors

Run the [same CLI commands](developer-workflow.md#common-tasks) in the container.
Use `.editorconfig` and `config/pyproject.toml` for save hooks. Run Ruff's safe
fixes before formatting. For TeX formatting on save, send the buffer through
`scripts/latex/format_tex.py --stdout <temporary-file> --source <original-file>`
inside the container so the wrapper can apply book-local macro rules.

Run `lake serve` from the container's `lean/` directory. For a host editor,
map file URIs between host and container paths, or use a remote editing session.
Preserve UTF-8 in Lean and in displayed code. Open the host copy of the CLI PDF
and configure the viewer's mapping if SyncTeX reports container paths.

## Integration check

When setting up an editor, save UTF-8 text, format a section using its original
path, build and open a PDF, and check Lean completion and diagnostic navigation.
Verify the Lean URI and SyncTeX path mappings separately.
