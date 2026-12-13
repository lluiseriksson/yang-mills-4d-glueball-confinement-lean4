# Blind review copy

**Published release v1.0.0.** Lluís Eriksson, Östersund, Sweden (editor@airr.science). This file is kept as the record of the blind review instructions. Rule #1395 kept the package local while the Gemini and Opus reviews were pending. Both reviews of the raw source then reported no unresolved material objections (Gemini: accept, 8.90/10; Claude Opus 5.5: accept with minor revisions, 7.80/10), and the hold was released. The manuscript, proofs, transcripts and theorem statements are unchanged from the reviewed copy.

## Reading order

1. Read the [manuscript](paper/main.pdf) independently. Record an initial assessment before consulting the supporting material. Each reviewer should work without the other reviewer's report or ratings.
2. Check Theorem 1 against [the combined Lean corollaries](verify/Joint.txt) and the [formal definitions](verify/definitions). Use the [statement concordance](STATEMENT_CONCORDANCE.md) to trace supporting statements. The [source index](verify/theorems.tsv) maps each printed type back to a source line at its own revision.
3. Run the offline commands below. The [reproduction guide](README.md) also explains how to rerun Lean and rebuild the PDF from scratch.

```sh
python3 -W error verify/verify_zero_float.py
pytest -W error
python3 -W error verify/check_package.py
sha256sum --strict --check SHA256SUMS
```

## Points for independent assessment

- Check normalization, the two time legs and reversal of backward letters. Does the reflection argument give both odd and even separations before any logarithms are used?
- Distinguish the fixed-width time limit, the force limit, product-order convergence of area cost and the averaged strip limit. Check the smaller-pair convention and the role of width zero in the Creutz sum.
- Check the color and coupling hypotheses in the all-time statements. In particular the SU(3) width-one bound includes the first interior square. The general fixed-width result is eventual.
- Identify which Hilbert space each claimed edge belongs to. Check the use of dense range at zero, preservation of the zeroth moment, the least energy in the plaquette channel and the proof at the critical exponent.
- Check the relation to the predecessor, to prior literature and to the fixed-spacing scope. Evaluate formal-to-prose correspondence independently of any favorable execution result.

For each material objection, give the precise location, the claim affected, the failure or missing implication and a proposed test or correction. Separate mathematical objections from editorial changes. Return an independent verdict and identify any checks that could not be reproduced.

## Evidence boundary

The three source trees match the R11, R12 and R13 Git objects listed in [the revision table](verify/revisions.tsv). Live queries used the corresponding compiled worktrees. Re-elaboration of the five entry modules against those imports reproduced their import lists and 72 declarations, including proof terms. The [individual endpoint reports](verify/endpoints) and [two joint corollaries](verify/Joint.txt) show the dependencies of the headline results.

The [kernel driver](verify/kernel/Replay.lean) traversed each project closure and found only `propext`, `Classical.choice` and `Quot.sound`. The table counts declarations separately at each pin. Every replay exclusion is a compiler-generated `_unsafe_rec` helper. The linked reports list them by name.

| Report | Distinct constants | Replayed over Mathlib | Excluded |
| --- | ---: | ---: | ---: |
| [R11](verify/kernel/R11.txt) | 5,550 | 5,536 | 14 |
| [R12](verify/kernel/R12.txt) | 5,728 | 5,713 | 15 |
| [R13](verify/kernel/R13.txt) | 5,884 | 5,869 | 15 |

The full cold source build and the 137 individual upstream oracle queries are provided as additional reproduction paths. They were not completed as separate runs for this review copy. No reviewer verdict or count of unresolved material objections is presumed.
