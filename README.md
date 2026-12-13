# String tension and the plaquette spectrum at strong coupling in four dimensions

**Lluís Eriksson · Östersund, Sweden · editor@airr.science · v1.0.0**

[![verify](https://github.com/lluiseriksson/yang-mills-4d-glueball-confinement-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/yang-mills-4d-glueball-confinement-lean4/actions/workflows/verify.yml)

Two independent blind ARR-ASSESS-2.0 reviews of the raw manuscript raised no unresolved material objection (Gemini: accept, 8.90/10; Claude Opus 5.5: accept with minor revisions, 7.80/10). The manuscript, proofs and theorem statements are published exactly as reviewed.

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Statement concordance](STATEMENT_CONCORDANCE.md) · [Review record](READY_FOR_GEMINI_REVIEW.md)

This sequel to [The Wilson area law at strong coupling in four dimensions, ARR-2026-1J66B9WCZJ9CHVJS](https://airr.science/papers/ARR-2026-1J66B9WCZJ9CHVJS/versions/v1/) treats the pure Wilson theory on the four-dimensional unit lattice. The log weight per face is the real fundamental trace times $\beta/k$. All results use $k\ge 2$ and $0<\beta\le\log(393/392)/4$.

The two-sided area law gives a finite static potential and a positive joint large-rectangle tension. At each width a Hankel shift has norm $e^{-V(R)}$. For the centered spatial plaquette a separate scalar measure belongs to the physical OS reconstruction. The minimum of its energy support is exactly the correlation decay rate and is at least $\log 2$. Neither an isolated eigenvalue nor a continuum mass gap is claimed. See Theorem 10 for the width and coupling restrictions on finite Creutz bounds.

## Four layers

| Layer | Contents |
| --- | --- |
| Mathematical argument | [19 pages](paper/main.pdf), [self-contained source](paper/main.tex) and [final build log](paper/main.log). Theorem 1 is on page 2. |
| Formal proof | [Three pins](verify/revisions.tsv), [R11](lean/R11), [R12](lean/R12) and [R13](lean/R13) with their project import closures, plus [two review corollaries](verify/Joint.lean). |
| Independent checks | [Exact arithmetic](verify/verify_zero_float.py) and [regressions](verify/tests). The examples test finite identities and constants. They cannot establish infinite-volume or limit assertions. |
| Review evidence | [Theorem index](verify/theorems.tsv), [types](verify/signatures), [definition bodies](verify/definitions), [endpoint axioms](verify/endpoints), [kernel reports](verify/kernel), [package checker](verify/check_package.py) and [SHA256SUMS](SHA256SUMS). |

## Offline checks

Run at the package root with Python 3.10 or later, pytest, GNU coreutils and Poppler. GNU Make groups these four commands as `make check`.

```sh
python3 -W error verify/verify_zero_float.py
pytest -W error
python3 -W error verify/check_package.py
sha256sum --strict --check SHA256SUMS
```

The exact verifier requires no numerical library. The three AST counts cover floating or complex literals, true division operators and direct floating or complex constructors. Ratios use `fractions.Fraction`. The finite checks include SU(2) paths on wrapping contours, a 72-element SU(3) trace sample, a two-atom rectangle model and a continuous measure with zero endpoint weight. These illustrative measures are specified independently of the field law.

The package checker reads the archived transcripts. It checks every source import against the stored Lean module traversal, cross-references the PDF headings, tests the query inventories, scans for proof escapes and compares a newly computed file list and digests with the manifest. The manifest covers every package file except itself. The pre-existing launcher files `job.log` and `prompt_astra_glueball_paper.md` are outside the package. Local Git, Lake, Python and pytest caches are excluded. Copy just the listed files and the manifest to reproduce the review bundle.

`make pdf` uses pdfLaTeX three times with shell escape disabled in temporary storage, checks the final log and compares the resulting bytes. The archived PDF uses TeX Live 2023 on Debian, including MathPazo, TeX Gyre, TikZ and microtype. Font and TeX versions can change the bytes. A manual build needs only `paper/main.tex` in an empty directory.

## Live proof checks

The Lean pin is `leanprover/lean4:v4.29.0-rc6` and the Mathlib revision is `07642720480157414db592fa85b626dafb71355b`. The archive contains only project sources and project configuration. External libraries and compiled objects are omitted. Each row of [revisions.tsv](verify/revisions.tsv) lists the tag, commit, worktree name, comma-separated roots, module count, signature count, definition count and optional upstream oracle count.

For the local worktree commands, `SPINE_REPO` defaults to the sibling repository `eriksson-prog-spine/spine-m3-r13-glueball-spectrum`. Set it to the R13 worktree in another location if necessary. Only the Git object comparison needs a single checkout. Cached checks also use the matching built R11 and R12 sibling worktrees. The tools read the upstream data and run Lean in the archived round directories.

| Command | Operation |
| --- | --- |
| `make sources` | Check all 668 pinned blobs, the three commit parents starting from R10, coverage of every changed project module and the three focal oracle extracts. |
| `make statements` | Compare live Lean signatures, definition bodies, three endpoint axiom reports and the review corollaries. |
| `make entries` | Re-elaborate all five proof entry files in temporary storage against their matching imports. Compare each import array and all 72 declarations, including proof terms, with the corresponding compiled objects using [Compare.lean](verify/kernel/Compare.lean). File layout and editor metadata are ignored. |
| `make kernel` | Load private bodies, require each queried name to be a theorem, reject project axioms and collect dependencies over every project declaration. Replay the distinct safe, nonpartial constants against a fresh Mathlib environment. The reports enumerate skipped declarations and names used in the theorem types. |
| `make replay` | Run the three live checks above after the Git comparison. |
| `make oracles` | Optional, slower individual `#print axioms` queries from the three upstream sections, using the local import roots. |
| `make fresh` | With `PACKAGES` set to a directory of built pinned external packages, elaborate from the archived sources into temporary storage, then run all three live checks on the new objects. No upstream project objects are used. |

The fresh build starts with all 208 R11 modules. At each subsequent pin it rebuilds new or changed modules and every transitive dependent, copying only unchanged objects with unchanged dependencies. `JOBS` defaults to two. Use `JOBS=1` on memory-constrained systems. The Lean project intentionally preserves the original Lake configuration. Only the named roots and their project imports are supplied. Avoid a bare top-level Lake build of unrelated libraries.

To use Lake independently, work in a disposable copy with Elan, Git and access to the pinned dependencies. From the package root, for the complete final result, run

```sh
cd lean/R13
lake exe cache get
lake build YangMills.OS.WilsonGlueballOS YangMills.OS.WilsonGlueballEdge YangMills.OS.OSVectorLaplace
lake env lean ../../verify/Joint.lean
lake env lean ../../verify/signatures/R13.lean
lake env lean ../../verify/definitions/R13.lean
lake env lean --run ../../verify/kernel/Replay.lean ../../verify/signatures/R13.lean
```

The earlier trees use the matching roots from the revision table. Lean verification checks the propositions and the dependencies it loads. Independent review still needs to check the model, conventions and correspondence of the prose. The source closures preserve their upstream GNU Affero General Public License version 3 in each round directory. The kernel driver adapts the predecessor's MIT-licensed review code, with its notice in [verify/kernel/LICENSE](verify/kernel/LICENSE).

## Licence

The paper, verification scripts and packaging are released under the [MIT License](LICENSE). The archived Lean sources under `lean/` are excluded from that grant. They remain under the upstream GNU Affero General Public License, version 3, as stated in each `lean/Rn/LICENSE`.
