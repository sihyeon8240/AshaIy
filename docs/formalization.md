# Lean formalization

This guide owns proof policy, prerequisites, Lean source layout, and checked-source
correspondence. The [writing guide](writing-guide.md#paired-mathematical-exposition-and-lean-code)
owns the presentation of mathematical explanation and Lean code.

## Authoring policy

For a new or mathematically revised formalized theorem, complete the Lean
statement and kernel-checked proof before writing the LaTeX. Motivation,
history, and examples need Lean when selected for formalization. Preserve the
existing scope for unrelated, typographical, and presentation edits.

1. Write the declaration and proof in the owning namespace, register its module
   in the `Textbooks` import closure, and run `ashaiy lean check`.
2. Write the statement and proof from the checked declaration in the
   [paired exposition format](writing-guide.md#paired-mathematical-exposition-and-lean-code).
   Explain supporting lemmas and automated steps that matter to the reasoning.
3. Register the LaTeX label and proof-index entry. Review statement and proof
   correspondence in both directions and run the
   [required checks](CONTRIBUTING.md#validation-by-change-category). If the
   intended mathematics changes, check Lean before revising the prose.

Contributors and reviewers judge authoring order and mathematical fidelity,
including for AI-assisted exposition.

### Displayed-code correspondence

Reproduce the owning `.lean` declaration in the displayed signature and proof
fragments. Presentation indentation may change. Imports, namespace context,
and the declaration-to-proof connector may stay outside the fragments. Explain
the context and preceding steps each fragment uses.

Update displayed code with its checked source, including for display-only edits.
Review the statement and each explanation/code pair against the whole declaration.
The proof-link check compares linked code fragments. Unannotated displays and the
mathematical meaning of every display require manual review.

To link a fragment, enclose its checked source in standalone comments
`-- textbook:begin <name>` and `-- textbook:end <name>`. Names start with a
lowercase letter, use lowercase letters, digits, and hyphens, and are unique
within the topic. Immediately before the argument-free `lean` environment, add:

```tex
% lean-source: lean/Textbooks/<Book>/Chapters/<Chapter>/<Topic>.lean#<name>
```

For an appendix, use `Appendices/<Appendix>` in place of `Chapters/<Chapter>`.
The check accepts uniform indentation shifts and requires exact whitespace
inside multiline literals. It rejects missing, changed, or cross-book fragments.
Rendering specimens remain unannotated unless backed by checked source.
See the [paired example](writing-guide.md#paired-mathematical-prose-and-lean-code).

## Lean readability

Use [DivisionAlgorithm.lean](../lean/Textbooks/ElementaryNumberTheory/Chapters/DivisibilityTheoryInTheIntegers/DivisionAlgorithm.lean)
as a layout reference.

- Separate setup, witness selection, claims, cases, and conclusion with one
  blank line. Keep related tactics for one goal or calculation together.
- Indent nested `by` proofs and branch bodies by two spaces. Align sibling
  `·` branches, named cases, and `calc` steps. Wrap long declaration hypotheses
  and conclusions with four-space continuations and aim for 100 columns.
- Put multi-step local proofs in indented blocks. Keep compact single-step
  arguments such as `by ring`. Preserve `<;>` goal behavior when wrapping.
- Explain non-obvious constraints in brief comments. Apply the same conventions
  to displayed code while preserving its correspondence with checked source.

## Dependency policy

Book modules may import Mathlib and their own book's modules; direct cross-book
imports are rejected. Use Mathlib for shared results. If it lacks one, contribute
upstream when practical or keep separate book-local proofs. Do not create a
shared foundation or re-export layer merely to hide Mathlib names.

Thin wrappers may adapt Mathlib to a book's printed formulation, notation, or
name. Keep them in the owning namespace as stable proof-index declarations.

## Book-owned prerequisite boundaries

Each book owns its logic, foundations, and prerequisites in
`lean/Textbooks/<Book>/formalization.md`, using the registered `lean_module`.
Books on foundations specify the object theory separately from Lean's
metatheory. Use checked results or explicit hypotheses to represent accepted
mathematical premises. All books follow the same kernel trust boundary.

Complete the [policy template](../common/templates/formalization.md) when
registering a Lean module and before formalizing results. Current policies:

- [Elementary Number Theory](../lean/Textbooks/ElementaryNumberTheory/formalization.md)
- [Linear Algebra](../lean/Textbooks/LinearAlgebra/formalization.md)
- [Mathematical Analysis](../lean/Textbooks/MathematicalAnalysis/formalization.md)

State starting structures, accepted results, core developments, and scoped
exceptions. Group routine facts and name results needed to delimit the scope.
Keep API details and proof recipes with their declarations or exposition and
coverage in the proof indexes. When first using a substantive result outside
the policy, record what is permitted, where, and why. Permissions are book-local.

## Proof roles and permitted dependencies

A declaration's kind follows its LaTeX environment; its role governs permitted
proof dependencies. Roles guide review and are not [proof-index fields](#linking-a-verified-proof).

| Proof role | Permitted proof dependencies |
|---|---|
| Prerequisite | Direct Mathlib citation within the owning book's accepted boundary; document its role as an assumed result. |
| Core result | Accepted prerequisites and earlier established results of the same book, with permitted bookkeeping lemmas. |
| Supporting lemma | Reuse Mathlib for logical, representational, and elementary computational steps within the book's boundary; classify substantive new mathematics as a prerequisite or core result. |

### Dependency review

Core proofs rely on accepted prerequisites and earlier local results. Retain
them when Mathlib has an equivalent theorem. An alternative proof using added
theory needs its own label and a scoped prerequisite. Keep the book's own
dependency order acyclic and consistent with its exposition.

Review proof dependencies, including typeclasses, simplification, and search.
Judge supporting lemmas by the mathematics they supply. The target's Mathlib
counterpart, an equivalent result, or an unaccepted stronger result cannot
supply the core argument. Use restricted automation such as `simp only [...]`
when needed to make the dependency boundary reviewable. Transitive
implementation dependencies inside Mathlib may follow Mathlib's own order.

### Declaration documentation

Start new or revised declaration docstrings with `Theorem:`, `Lemma:`,
`Proposition:`, `Corollary:`, or `Definition:` as appropriate. The kind follows
the printed or intended LaTeX environment. Each proved kind uses Lean's
`theorem`. For a printed axiom, use `Axiom:` and model it with explicit
hypotheses, assumption fields, or a checked result whose role is explained.
All declarations remain subject to the [axiom audit](#validation-commands).

State the mathematical role, essential hypotheses, and any definition
conventions. Explain non-obvious dependency choices at the use site. Keep
textbook numbers and proof-role tags out of docstrings and put links in
`proofs.yml`. Module documentation can describe shared dependencies. Apply
these conventions when declarations are revised.

## Statements and citation policy

Match the textbook's domains, quantifiers, hypotheses, and conclusion. Use
Mathlib's statement shape when the assumptions, result, and generality agree.
Use a book-local specialization when needed to preserve the textbook's
generality or typeclass assumptions.

Cite earlier local results in subsequent core proofs. Cite accepted Mathlib
prerequisites directly or through a thin book-local wrapper. Keep comparison-only
inventories of Mathlib counterparts out of the Lean sources.
Follow [dependency review](#dependency-review) for all citations.

### Mathematical language and standard interfaces

Use types for ambient spaces, `Set` for subsets, subtypes for subsets treated
as spaces, and functions for indexed families. The printed exposition can
use ordinary set-and-function language. For books on foundations, specify the
object theory in the book's [prerequisite policy](#book-owned-prerequisite-boundaries).

Use standard Mathlib interfaces and explain their elementary characterizations
in the textbook. Introduce a local construction when it is part of the lesson
or the textbook convention differs. Preserve empty cases, keep balls distinct
from general neighborhoods, and prove substantive textbook characterizations
locally.

## Declaration naming

Follow [Mathlib naming conventions](https://leanprover-community.github.io/contribute/naming.html):
theorem names use `snake_case`, ordinary definitions use `lowerCamelCase`, and
types and structures use `UpperCamelCase`, subject to Mathlib's detailed rules
such as retaining the spelling of a definition embedded in a theorem name.
Keep declarations under `<Book>.ChapterName`, where `<Book>` is the registered
`lean_module` and `ChapterName` is the entry's stable `lean_namespace` in
`chapters/chapters.yml`. Appendices use `<Book>.Appendices.AppendixName`, with
`lean_namespace` in `appendices/appendices.yml` supplying `AppendixName`.
Reading order does not affect names. Do not
include `Textbooks` in declaration namespaces. Definitions and reusable lemmas
belong to their owning chapter too; use `private lemma` for helpers needed only
inside one file. Topic filenames do not add a required namespace level.
Use mathematical names rather than printed theorem numbers. Prefer the Mathlib
basename for a matching statement when it fits the local namespace; otherwise
name the actual hypotheses and conclusion. Avoid temporary names such as `my_`,
`textbook_`, `_proof`, or `_v2` as substitutes for mathematical meaning.

Apply these rules to new declarations. Rename existing declarations when they
are next revised for formalization, updating all uses and proof-index entries
together; documentation-only policy changes need not rename checked declarations.

## Source layout

Before adding a book's first Lean source, complete its
[prerequisite policy](#book-owned-prerequisite-boundaries), then:

1. Set a unique UpperCamelCase `lean_module` in its `config/books.yml` record.
2. Set the stable `lean_namespace` in the corresponding textbook's
   `chapters/chapters.yml` or `appendices/appendices.yml`.
3. Create topic sources and a `modules.yml` in the matching directory below.
4. Run `ashaiy generated generate --book <slug>`, then `ashaiy lean check`.

| Path under `lean/` | Role |
|---|---|
| `Textbooks.lean` | Generated project aggregation |
| `Textbooks/<Book>/All.lean` | Generated book aggregation |
| `Textbooks/<Book>/GeneratedModules/Chapters/ChapterName.lean` | Generated chapter aggregation |
| `Textbooks/<Book>/Chapters/ChapterName/<Topic>.lean` | Chapter mathematics, including its first result |
| `Textbooks/<Book>/GeneratedModules/Appendices/AppendixName.lean` | Generated appendix aggregation |
| `Textbooks/<Book>/Appendices/AppendixName/<Topic>.lean` | Appendix mathematics |

Use descriptive UpperCamelCase ASCII topic filenames with letters and digits.
Group related definitions, helpers, and core results by mathematical topic; one
substantial theorem may fill a topic. Split by distinct responsibilities or
imports, not line count. Aggregation files contain no mathematical declarations
and must not be hand-edited. `All.lean` is the only book-level Lean file.

Register topic filenames without extensions in each chapter or appendix's
`modules.yml`, in reading order:

```yaml
schema_version: 1

modules:
  - DivisionAlgorithm
  - GreatestCommonDivisor
```

Regenerate after adding, removing, or reordering topics. The generated `All.lean`
imports chapter aggregations in `chapters/chapters.yml` order, followed by
appendix aggregations in `appendices/appendices.yml` order. Each aggregation imports the
topics listed in the corresponding `modules.yml`. Each formalized entry declares
its stable `lean_namespace` in the contents manifest. Names must be unique
within each list and use UpperCamelCase ASCII letters and digits. `All`,
`Appendices`, and the numbered forms `ChapterNN` and `AppendixNN` are reserved.
Keep filenames stable when changing reading order. No manifest is needed for a
chapter without a Lean directory. An existing empty directory may use `modules: []`.
When removing the last topic, also remove its generated aggregation file.
Import required results explicitly inside topic sources; these imports determine
dependencies and must remain acyclic. Do not create empty topic placeholders.
See the [architecture contract](architecture.md) for
manifest validation and generated-file ownership.

Module paths and declaration namespaces are separate. For example,
`import Textbooks.ElementaryNumberTheory.Chapters.DivisibilityTheoryInTheIntegers.DivisionAlgorithm` loads
results declared in `namespace ElementaryNumberTheory.DivisibilityTheoryInTheIntegers`. Retain
`Textbooks` in filesystem paths and imports, but not in declaration names.
Moving a declaration between topic files within a chapter must preserve its
public name and proof-index link.

Use textbook sections as the default topic boundaries without requiring one
Lean file per section. Proof-link checks enforce registered declarations' path
and namespace shape; reviewers assess topic coherence and unregistered names.

`lean/lakefile.toml` sets `autoImplicit = false` project-wide. Check the global
Lean options before adding module-local settings; do not repeat those defaults.
Do not use `sorry`, `admit`, or new unchecked `axiom` declarations in checked
sources.

Use the Lean module system: begin each topic file with `module` and place
reusable mathematical declarations in a `public section`. Use `public import`
for dependencies of the public mathematical interface; keep proof-only imports,
including tactics, private with plain `import`. Generated aggregation modules
use `public import` to export their topics. Mark a definition `@[expose]` only
when its body must unfold across module boundaries; keep implementation details
and local helpers private.

## Linking a verified proof

A verified LaTeX theorem needs two parts:

1. A repository-global theorem label such as `ma:thm:compactness`.
2. An entry in the matching chapter or appendix shard below naming its Lean
   proof declaration.

Each shard is owned by one registered book and one chapter or appendix:

| LaTeX source directory | Proof-index shard | Lean namespace |
|---|---|---|
| `books/<book>/chapters/topic/` | `lean/Textbooks/<Book>/Chapters/Topic/proofs.yml` | `<Book>.Topic` |
| `books/<book>/appendices/topic/` | `lean/Textbooks/<Book>/Appendices/Topic/proofs.yml` | `<Book>.Appendices.Topic` |

Create `proofs.yml` when registering the first result in a chapter or appendix.
The loader reads existing indexes in book and contents order and rejects indexes
outside registered directories. To remove all links from an existing index, first
commit `proofs: []`. CI compares deleted indexes with the base revision and
rejects deletion of a populated index for a chapter or appendix that still exists.

Both shard kinds use the same entry schema:

```yaml
proofs:
  - id: ma:thm:compactness
    declaration: MathematicalAnalysis.BasicTopology.compactness
```

Use the actual checked declaration and label. Entries contain only `id` and
`declaration`. The book registry and the entry's `lean_namespace` map the shard
path to its owning TeX chapter or appendix. The shard supplies `book`,
`chapter`, and `kind`, and the label identifies the TeX source.
Labels must belong to a `theorem`, `lemma`, `proposition`, or `corollary`
environment within that shard's source directory. A theorem-like label on a
section, definition, equation, or literal code sample is not a verified result.
Labels and declarations must be unique across both kinds of shard.
Register only results already present in these LaTeX environments. Keep Lean-only
helper results in the Lean sources without proof-index entries until they have
a corresponding textbook result.

Appendix proofs follow the same book policies and review requirements; include
them in its generated aggregation and reuse earlier results within that book.

## Validation commands

| Command | Purpose |
|---|---|
| `ashaiy check proof-links` | Check label and declaration ownership, module paths, import reachability, forbidden source markers, and linked code fragments without running Lean |
| `ashaiy lean build` | Build the pinned Lean project |
| `ashaiy lean check` | Build Lean, check proof links, and audit declarations and axiom dependencies |
| `ashaiy check all --strict` | Run source, formatting, and Lean checks before building and strictly checking PDFs |

Initialize or refresh Lean caches with `ashaiy lean prepare`.
See the [development environment](developer-workflow.md#development-environment).

Checked sources reject `sorry`, `admit`, and new unchecked `axiom` declarations.
The [Lean audit](../scripts/lean/lean-proof-audit.lean) loads private and public
declarations. Each registered declaration must exist, be safe, and have a
proposition type. The audit rejects repository-defined axioms, including private
and unused ones and those in the root module. It checks transitive axiom
dependencies of all imported textbook declarations, including helpers. The
allowlist is `propext`, `Classical.choice`, and `Quot.sound`. Source scanning also
catches unfinished anonymous examples absent from the imported environment.

Manually review natural-language fidelity, unannotated displays, prerequisite
compliance, and proof order. The metatheory allowlist governs kernel trust.
Each book's prerequisite policy governs the mathematics used in its proofs.

## Dependency updates

Change `LEAN_VERSION` and `LEAN_TOOLCHAIN` together in `config/toolchain.env`,
then run `ashaiy config generate` to synchronize `lean/lean-toolchain` and the
Mathlib release in `lean/lakefile.toml`. Do not edit generated values directly.
Run `lake update` inside `lean/`, review `lean/lake-manifest.json`, and regenerate
configuration to refresh the shared preface's resolved Mathlib version and commit.
Run `ashaiy config check`, `ashaiy lean check`, and the
[shared-dependency checks](CONTRIBUTING.md#validation-by-change-category).
Commit configuration, synchronized consumers, and the lock together. Ordinary
checks must not run `lake update`.

## Scope and coverage

Do not claim that an entire textbook is formally verified merely because the
Lean project builds. Coverage counts textbook theorem, lemma, proposition, and
corollary environments linked through chapter and appendix `proofs.yml` files,
once per environment, relative to all such environments in the book. Lean-only
results, comments, and literal code samples are excluded; unlabeled environments
remain in the denominator. Multiple labels never count a result more than once,
so coverage cannot exceed 100%.
