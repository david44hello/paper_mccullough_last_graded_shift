<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given classical commutative-algebra existence results passed as explicit typed hypotheses (listed below; zero custom Lean axioms; those external inputs are not proved in this repository): 8 compared declarations covering Theorem 1.1, Lemma 2.1, and Corollaries 3.1, 3.2, and 3.3 (3 unconditional given the objects in the printed statements, and 5 taking linear-section existence as an explicit typed hypothesis).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the main proof checker built and checked the library | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 8 compared theorems match their stated Lean declarations in `McCulloughShiftChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mccullough_last_graded_shift/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: *McCullough's (2021) Conjecture on the Last Maximal Graded Shift Holds, Even Without Depth Assumptions*

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mccullough_last_graded_shift).

Theorem numbers as in version 1 of the paper.

## Results Covered

This folder contains the Lean 4 formalization of all numbered results of version 1 of the paper. All **8** compared declarations in `McCulloughShiftChallenge.lean` and `McCulloughShift/Paper/Statements.lean` are proved using only Lean's three standard axioms, with zero `sorry` in `McCulloughShift/` and zero custom axioms:

- **Theorem 1.1** (`McCulloughShift.theorem_1_1_last`): for a graded `S`-module `M` with minimal graded free resolution `F` of length `p`, an ideal `J ≤ Ann_S(M)` with graded free resolution `G` of `S/J` (`G_0 = S`), and any `q` with `q = 0` or `HasLinearSection k n J q`, proves both `q ≤ p` and `T_p(M) ≤ T_{p-q}(M) + T_q(S/J)` in `WithBot ℤ`.
- **Lemma 2.1** (`McCulloughShift.lemma_2_1_detect`): unconditional nonvanishing `η_q ⊗_S R/(y_1, ..., y_q) ≠ 0` on any linear `q`-plane section `sec : LinearSectionData k n J q` with `q ≥ 1`, proved directly via the paper's self-contained descending dual-Koszul homotopy argument.
- **Corollary 3.1** (`McCulloughShift.corollary_3_1_multiplicity` and `McCulloughShift.corollary_3_1_multiplicity_eq`): unconditional degreewise bound `β_{p,d}(M) ≤ ∑_{u,v} β_{q,u}(S/J) β_{p-q,v}(M) dim_K B_{u+v-d}` and the equality-case top-shift multiplicity product bound `β_{p, u_0+v_0}(M) ≤ β_{q, u_0}(S/J) β_{p-q, v_0}(M)`.
- **Corollary 3.2** (`McCulloughShift.corollary_3_2_regseq`): for a homogeneous weakly `S`-regular sequence `f_1, ..., f_q ∈ Ann_S(M)` of degrees `d_1, ..., d_q` admitting a linear `q`-plane section (or `q = 0`), proves `q ≤ p` and `T_p(M) ≤ T_{p-q}(M) + ∑_j d_j` via the explicitly constructed graded Koszul resolution `gradedKoszulIdealRes`.
- **Corollary 3.3** (`McCulloughShift.corollary_3_3_weak`, `McCulloughShift.corollary_3_3_weak_le_two_c_add_one`, and `McCulloughShift.corollary_3_3_weak_le_five`): weak convexity `T_p(S/I) ≤ T_i(S/I) + T_{p-i}(S/I)` for every split `0 ≤ i ≤ p` with `min(i, p - i)` admitting a linear section (or `0`), for all splits whenever `p ≤ 2c + 1`, and for all splits whenever `p ≤ 5` (including `4 = 2 + 2`) via UFD homogeneous greatest common divisor extraction `I = f I'` and height-at-least-2 reduction.

Concrete compiled witnesses in `McCulloughShift/Paper/Examples.lean` verify that all hypotheses (including `LinearSectionData`, `HasLinearSection`, `IdealFreeRes`, `IsMinimal`, `HasLength`, and weak regularity) hold simultaneously on nontrivial ideals in both `n = 2, q = 2` and `n = 3, q = 2 < n`.

## Explicit Classical Inputs (Zero Custom Axioms)

No custom Lean `axiom` declarations are used. Two classical commutative-algebra existence facts are passed as explicit typed parameters and are not proved in this repository:

1. **Linear `q`-plane section existence (`HasLinearSection k n J q`, prime avoidance / Noether normalization over an infinite field extension):** for a proper homogeneous ideal `J ⊂ S = k[x_1, ..., x_n]` and `1 ≤ q ≤ ht J`, existence of a field extension `K/k`, a surjective degree-1 `K`-algebra map `π : K[x_1, ..., x_n] → K[t_1, ..., t_q]`, and a homogeneous weakly regular sequence `y_1, ..., y_q ∈ J_K R` of positive degrees. This enters `theorem_1_1_last`, `corollary_3_2_regseq`, `corollary_3_3_weak`, `corollary_3_3_weak_le_two_c_add_one`, and `corollary_3_3_weak_le_five` as an explicit hypothesis.
2. **Existence of finite minimal graded free resolutions (`GradedFreeResolution M`, `IdealFreeRes k n J`, Hilbert's Syzygy Theorem):** the resolutions `F` of `M` (minimal of length `p`) and `G` of `S/J` (with `G_0 = S`) are passed explicitly as input structures rather than constructed from an arbitrary module presentation. By contrast, the graded Koszul resolution of a regular sequence, Koszul and dual-Koszul exactness, minimal graded Nakayama vanishing, UFD homogeneous divisor factorization, and the bound `q ≤ p` are proved inside the library.

## What is not in Lean

The two classical existence inputs above (`HasLinearSection` by prime avoidance / Noether normalization over an infinite field extension, and existence of finite minimal graded free resolutions by Hilbert's Syzygy Theorem) are not proved in this repository and enter strictly as explicit typed parameters of the Lean statements. All results stated in version 1 of the paper (Theorem 1.1, Lemma 2.1, and Corollaries 3.1, 3.2, and 3.3) are proved from those inputs without custom axioms.

For the detailed file map, definitions, and proof notes, see [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which selects the pinned toolchain in `lean-toolchain`), then from this `lean/` directory run:

```sh
lake build McCulloughShift McCulloughShiftChallenge McCulloughShiftSolution && lake env lean PrintAxioms.lean
```

Expected output: `Build completed successfully`, followed by eight `#print axioms` lines listing only Lean's three standard axioms, with zero errors and zero `sorry` in `McCulloughShift/`.

To run the statement comparator as well:

```sh
lake --no-cache comparator --config=comparator.json
```

Expected final line: `Your solution is okay!`

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
