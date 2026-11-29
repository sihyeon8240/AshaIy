# Textbook writing guide

This guide owns LaTeX authoring and mathematical exposition. Structural rules
and paired exposition for new or mathematically revised formalized theorems are
required; other prose and proof-layout conventions are recommendations. Follow
the [Lean-first policy](formalization.md#authoring-policy) before writing formalized results.

## Book structure and manifests

### Creating and registering a book

```sh
ashaiy book new --slug <slug> --title "<title>"
ashaiy config generate
ashaiy config check
```

`book new` copies the selected LaTeX and contents templates, initializes the
bibliography, creates the first chapter and section, and registers the book.
It disables site and release publication pending review. Add
`--label-prefix <prefix>` if the slug initials already belong to another book.
The lower-level `books.py add` registers an existing directory using registry
defaults.

Review and commit the new sources, registry, and synchronized files together.
When registering a Lean module, create and complete the book's
[prerequisite policy](formalization.md#book-owned-prerequisite-boundaries) from
the [policy template](../common/templates/formalization.md).

### Generated assembly and section files

Write one `section-name.tex` per logical section with its body and labels.
Edit the manifests to change chapter and section commands in the generated
assembly. Keep slugs stable when changing titles or reading order.
See [assembly ownership](architecture.md#book-assembly-and-file-responsibilities).

### Contents manifests and metadata

Add a chapter to `chapters/chapters.yml` under `chapters`. For an appendix,
use `appendices/appendices.yml`, creating it when adding the first appendix.
Set a stable `lean_namespace` before adding Lean sources. For example, an entry
in `chapters` might be:

```yaml
  - slug: vector-spaces
    title: Vector Spaces
    lean_namespace: VectorSpaces
```

Add the corresponding `chapters/vector-spaces/sections.yml`:

```yaml
schema_version: 1
sections:
  - slug: linear-combinations
    title: Linear Combinations
```

Write `chapters/vector-spaces/linear-combinations.tex`, or add just the section
entry and source file when the chapter already exists. Use descriptive ASCII
slugs that preserve meaningful identifiers, such as `functions-of-class-l2`.
Titles may contain LaTeX and `\texorpdfstring` alternatives.

```sh
ashaiy contents generate --book <slug>
ashaiy contents check --book <slug>
```

Commit manifests, sources, and generated assembly together after the
[required checks](CONTRIBUTING.md#validation-by-change-category). For registry
edits, follow the [registry synchronization steps](site-metadata.md#registry-fields).

### Authoring and style files

Use [macro manifests](macros.md) for mathematical commands and shared styles
for package loading and typography.

Files such as `context.tex` containing AI question context are authoring aids,
not PDF inputs. Do not add them to the build graph.

## LaTeX document structure

### Theorem environments

The public environments are `axiom`, `theorem`, `lemma`, `proposition`,
`corollary`, `definition`, `example`, `exercise`, `problem`, `solution`,
`remark`, and `proof`. Use `axiom` for assumptions that establish the formal
setting, and `definition` for new mathematical objects, properties, and
relations. Within each section, axiom through exercise share one numbered
sequence. Problem uses a separate section-scoped sequence. Solution and remark
are unnumbered; proof is the standard `amsthm` environment. Use `ax` as the
label type for numbered axioms.

A leading `enumerate`, `itemize`, or `description` starts below the theorem or
proof heading; ordinary prose still follows its heading on the same line.
Declare environments and layout policies through the shared
[theorem manifest](theorems.md), then run `ashaiy theorems generate`.

For formalized results, preserve the environment kind in the Lean docstring
under [declaration documentation](formalization.md#declaration-documentation).
A printed axiom must use explicit assumptions or a checked result, never a new
unchecked Lean `axiom`.

### Labels and references

New labels use `<course-prefix>:<type>:<descriptive-name>`. Use the owning
book's `label_prefix` from `config/books.yml`; do not copy a repository-wide prefix list
into documentation. The supported label syntax and structural policy are defined
in [the architecture guide](architecture.md#labels).
Preserve existing labels. Only replace a duplicate or broken label and update every
reference. Put a numbered environment's `\label` on the same source line as its
`\begin{...}` declaration so that the environment and its repository-global
identifier remain visibly paired.

### Bibliographies and source notes

Each book uses BibLaTeX with the Biber backend. Its `resources/references.bib` file is the
authoritative bibliography source. `sorting=none` lists entries in citation order.
The generated backmatter uses `\nocite{*}` to include uncited entries too.
Use prose or a footnote when no source-note environment is defined.

## Mathematical writing

### Paired mathematical exposition and Lean code

For new or mathematically revised theorems selected for formalization, present
mathematical explanation together with the corresponding Lean code:

- Keep the statement in its numbered mathematical environment with its label.
  Pair the natural-language statement with the corresponding Lean declaration
  signature, preserving domains, hypotheses, quantifiers, and conclusion.
- Keep the proof in a separate `proof` environment. Organize it into successive
  mathematical reasoning units, each with an explanation followed by the
  corresponding Lean proof fragment. A unit may contain several tactics; do not
  divide the exposition mechanically at every code line.
  Use a separate `lean` environment for each substantive unit, including major
  cases or implication directions; blank lines in one box do not replace pairs.
- Write the explanations so that they form a readable mathematical proof even
  when the code is skipped. Explain constructions, deductions, and necessary
  calculations rather than tactic syntax or implementation details. Expand
  automated reasoning when its mathematical justification matters to the reader.
- Keep fragments in proof order and make their dependence on preceding steps
  clear. A displayed fragment may rely on the declaration context and earlier
  fragments; it need not be a standalone Lean program.

Follow the [authoring policy](formalization.md#authoring-policy) for applicability
and the [displayed-code policy](formalization.md#displayed-code-correspondence)
for source correspondence and review. The LaTeX interface is described
[below](#paired-mathematical-prose-and-lean-code).

### Logical introductions

- Use `Let` or `Define` for objects and notation. Use `Let` to choose a witness
  whose existence has been established.
- Use `Suppose` for hypotheses and cases, `Assume` for temporary assumptions
  in proofs by contradiction, and `If` for conditional statements.

When necessary, state the domain of an arbitrary element and say when you pass
from its pointwise property to a universal conclusion. An arbitrary-element
argument also works for an empty domain. Establish nonemptiness before choosing
an element or taking a minimum or maximum.

### Definitions and equalities

Prefer `\coloneqq` when an explicit formula introduces new notation or a new
object, including pointwise definitions of functions and sequences and notation
introduced with `where` or `say`. The ordinary equals sign remains appropriate
for asserted equalities, calculations, equations, and the selection of a
particular value. Thus write `Define $f$ by
$f(x) \coloneqq x^{2}$.` and `where $e_{1} \coloneqq (1,0,\dots,0)$`, but
write `Let $\varepsilon = 1$.` when choosing a value and retain `=` in a
condition such as `x=y`.

### Terminology and emphasis

Prefer `\textbf{...}` for a term at the point where it is defined and
`\emph{...}` for ordinary rhetorical emphasis and conventional proof
qualifiers. If without loss of generality is abbreviated, prefer `\emph{WLOG}`;
spelling out the phrase is equally acceptable.

### Proof organization

Connect each deduction to its purpose. Optional labels such as `Injectivity`
or `Inductive step` can make repeated obligations easier to scan. Formalized
proofs use the [paired format](#paired-mathematical-exposition-and-lean-code).

## LaTeX source conventions

### Command ownership

Shared mathematical commands are declared in `common/styles/macros.yml`; book-specific
additions belong in `books/<slug>/resources/macros.yml`. Check those files before
introducing or documenting a command, then run `ashaiy macros generate`.
See [LaTeX macros](macros.md) for argument signatures and generated packages.

### Paired mathematical prose and Lean code

Place each literal code fragment in an argument-free `lean` environment
immediately after its mathematical explanation. Close with `\end{lean}` on its
own line. The formatter preserves relative Lean indentation and the whitespace
of blocks containing multiline strings. Review page breaks for detached
explanations, overflow, and awkward transitions.

This example uses a hypothetical topic file
`lean/Textbooks/LinearAlgebra/Chapters/VectorSpaces/Equality.lean`:

```lean
module

public section

namespace LinearAlgebra.VectorSpaces

universe u

/-- Lemma: equality is symmetric. -/
-- textbook:begin equality-symmetry
theorem symmetry_of_eq {α : Type u} {x y : α} (h : x = y) : y = x
-- textbook:end equality-symmetry
    := by
  -- textbook:begin equality-symmetry-proof
  exact h.symm
  -- textbook:end equality-symmetry-proof

end LinearAlgebra.VectorSpaces
```

The TeX source pairs the statement and proof with those fragments:

```tex
\begin{lemma}\label{la:lem:symmetry-of-eq}
  Suppose $x$ and $y$ are elements of the same type and $x=y$.
  Then $y=x$.
  % lean-source: lean/Textbooks/LinearAlgebra/Chapters/VectorSpaces/Equality.lean#equality-symmetry
  \begin{lean}
theorem symmetry_of_eq {α : Type u} {x y : α} (h : x = y) : y = x
  \end{lean}
\end{lemma}

\begin{proof}
  Symmetry of equality reverses the given equality.
  % lean-source: lean/Textbooks/LinearAlgebra/Chapters/VectorSpaces/Equality.lean#equality-symmetry-proof
  \begin{lean}
exact h.symm
  \end{lean}
\end{proof}
```

For an actual result, [register the topic](formalization.md#source-layout) and
[link the label to the checked declaration](formalization.md#linking-a-verified-proof).
Review the [displayed-code correspondence](formalization.md#displayed-code-correspondence).

### Fonts and Unicode

Store source as UTF-8 with LF line endings. Use math mode and existing macros
for LaTeX mathematics. Preserve the checked Unicode identifiers and notation
in Lean code, alongside language-appropriate Unicode in prose and bookmarks.
Use LaTeX spacing commands for layout and preserve necessary combining
characters and existing `\texorpdfstring` alternatives.

`common/styles/code.sty` owns code fonts and fallback. For new glyphs, update
[the Lean glyph fixture](../tests/fixtures/lean-glyphs.tex) and test with
`python3 -m unittest discover -t . -s tests/latex -p 'test_code_fonts.py' -v`.
Review `build/font-check/lean-fonts.pdf` and the affected pages for wrapping
and clipping. Shared font changes require the
[complete validation suites](CONTRIBUTING.md#validation-by-change-category).

### Braces in command arguments and scripts

Prefer braces around every mandatory command argument and every subscript or
superscript argument, including single characters. For example, write
`\frac{1}{n}`, `N_{r}(p)`, `\mathcal{G}_{2}(b)`, and `x^{2}`.

VS Code formatting on save and `ashaiy format tex` add these braces to math
scripts and registered standard command arguments, such as `\int_0^1`,
`\frac12`, `\sqrt x`, and `\mathcal G`. Optional arguments such as the index in
`\sqrt[3]{x}` retain their square brackets. The supported command names and
argument signatures live in
[`command_specs.py`](../scripts/latex/command_specs.py) and the macro manifests.

The normalizer distinguishes math from text and preserves comments, literal
code, macro definitions, and braced arguments of unregistered commands.
Registered user macros follow the [manifest contract](macros.md); the formatter
does not expand unregistered macros or infer their argument conventions.
