# Lean 4 Machine Audit — Version 1 (Full Formalization)

- **Toolchain:** `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`), `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Compared declarations:** `8` (`3` unconditional `PROVED` + `5` `PROVED_GIVEN` taking `HasLinearSection` as an explicit typed hypothesis).
- **Custom axioms:** `0`.
- **Proof-library `sorry` count (`McCulloughShift/`):** `0` (`McCulloughShiftChallenge.lean` contains `8` `sorry` placeholders matching `comparator.json`).
- **Non-vacuity witnesses (`McCulloughShift/Paper/Examples.lean`):** concrete compiled examples for `I = (x₀², x₁²)` in `ℚ[x₀, x₁]` (`n = 2, q = 2`) and in `ℚ[x₀, x₁, x₂]` (`n = 3, q = 2 < n`, linear 2-plane `x₂ = 0`).
- **Kernel checks passed:**
  - `lake build McCulloughShift McCulloughShiftChallenge McCulloughShiftSolution` — passed (`4345` jobs, `0` errors, `0` warnings in `McCulloughShift/`).
  - `lake env lean PrintAxioms.lean` — `8 / 8` compared declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - `LEAN_NUM_THREADS=1 lake env leanchecker McCulloughShift` — passed (exit `0`).
  - Heavy-proof heartbeat screen (`100M` heartbeat budget) — `0 / 541` declarations over budget.
  - Standard Comparator (`comparator.json`, Lean default kernel) — `Your solution is okay!`.
  - Multi-kernel Comparator (`con-leche`, `con-ron`, `lean4lean`, `leanchecker-paranoid`, bundled `nanoda 0.4.31`, standalone `nanoda 0.4.32`, and Lean default kernel — all 7 checker runs) — `Your solution is okay!`.

## Compared Declarations (`8 / 8` Standard Axioms Only)

| # | Declaration | Paper Ref (v1) | Status | Axioms |
| --- | --- | --- | --- | --- |
| 1 | `McCulloughShift.theorem_1_1_last` | Theorem 1.1 | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 2 | `McCulloughShift.lemma_2_1_detect` | Lemma 2.1 | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 3 | `McCulloughShift.corollary_3_1_multiplicity` | Corollary 3.1 (degreewise) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 4 | `McCulloughShift.corollary_3_1_multiplicity_eq` | Corollary 3.1 (equality case) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| 5 | `McCulloughShift.corollary_3_2_regseq` | Corollary 3.2 | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 6 | `McCulloughShift.corollary_3_3_weak` | Corollary 3.3 (single split) | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 7 | `McCulloughShift.corollary_3_3_weak_le_two_c_add_one` | Corollary 3.3 (`p ≤ 2c + 1`) | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
| 8 | `McCulloughShift.corollary_3_3_weak_le_five` | Corollary 3.3 (`p ≤ 5`) | PROVED_GIVEN | `[propext, Classical.choice, Quot.sound]` |
