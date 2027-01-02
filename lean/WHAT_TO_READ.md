# What to Read — Lean 4 Formalization Guide (Version 1)

This guide explains the structure, shared definitions, explicit assumptions, and proof architecture of the **8** machine-checked compared declarations in `McCulloughShift` (matching **version 1** of the paper).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Shared Definitions (`McCulloughShift/Defs/GradedFree.lean`)

All custom definitions appearing in the 8 compared theorem statements live in `McCulloughShift/Defs/GradedFree.lean`:

- `Poly k n`: the standard graded polynomial ring `S = k[x₁, ..., xₙ] = MvPolynomial (Fin n) k`.
- `homMaxIdeal k n`: the homogeneous maximal ideal `𝔪 = ker(constantCoeff)`.
- `PolyHomogInt f m`: homogeneity of integer degree `m` (`f.IsHomogeneous m.toNat` for `0 ≤ m`, and `f = 0` for `m < 0`).
- `GradedFreeMod k n`: finite graded free `S`-module `⨁_{a ∈ Idx} S(-shift a)`, with `rank`, graded Betti multiplicity `shiftMult`, maximal shift `maxShift : WithBot ℤ` (`⊥` representing `-∞`), `dual`, and `shiftBy`.
- `IsHomogMat`, `IsMinimalMat`, `GradedFreeComplex`, `ExactPos`, `IsMinimal`, `HasLength`, `betti`, `maxShiftAt`: complexes of finite graded free `S`-modules, positive-degree exactness, minimality (entries in `𝔪`), and resolution length `p` (`rank (term p) > 0` and `rank (term i) = 0` for `i > p`).
- `IdealFreeRes k n J` and `GradedFreeResolution M`: graded free resolutions of `S/J` (with `G₀ = S(-0)` and `im(d₀) = J`) and of a general `S`-module `M` (with surjective `aug : F₀ → M` and `ker(aug) = im(d₀)`).
- `GradedChainMap G P δ`: homogeneous chain maps of internal degree `δ`.
- `LinearSectionData k n J q` and `HasLinearSection k n J q`: a linear `q`-plane section `π : K[x₁, ..., xₙ] → K[t₁, ..., t_q]` over a field extension `K/k` together with a homogeneous weakly `R`-regular sequence `y₁, ..., y_q ∈ J_K R` of positive degrees, plus `quotRing = R/(y₁, ..., y_q)`, `quotGradedPiece` (`B_t`), and `mapModSectionNonzero`.

## 2. Proof Modules and Theorem Guide

- `McCulloughShift/Proofs/KoszulDual.lean`: cast-free Koszul complex `koszulIdx` / `koszulD`, forward exactness `koszulD_exact`, dual exactness and top-cocycle characterization `koszulD_dual_exact_and_top` on any weakly regular sequence, regularity of variable powers `mvPolynomial_pow_X_isWeaklyRegular`, and the graded Koszul resolution `gradedKoszulIdealRes` with its minimality, length `q`, and top shift `∑ d_j`.
- `McCulloughShift/Proofs/Detect.lean`: base-change exactness along arbitrary field extensions `ι : k →+* K` (`baseChange_exactPos`), Koszul-to-resolution lifting (`liftKoszulToRes`), and **Lemma 2.1** (`lemma_detect` / `lemma_2_1_detect`) proved directly via the paper's self-contained descending dual-Koszul homotopy argument.
- `McCulloughShift/Proofs/ActionLift.lean`: homogeneous vector projection (`vecHomogProj`), graded positive exactness (`graded_exactPos`), the internal-degree-0 action lift `μ : G ⊗_S F → F` (`exists_action_lift`), the reversed dual complex `reversedDual` (preserving minimality), the comparison chain map `comparisonChainMapOfComplex`, and **Theorem 1.1** (`theorem_last` / `theorem_1_1_last`), which establishes both `q ≤ p` and `T_p(M) ≤ T_{p-q}(M) + T_q(S/J)`.
- `McCulloughShift/Proofs/Consequences.lean`:
  - **Corollary 3.1** (`corollary_3_1_multiplicity` and `corollary_3_1_multiplicity_eq`): constructs the `K`-linear injection from `DegIdx → K` into the degree-graded entries of `η_q ⊗_S B` and applies `Module.finrank` bounds.
  - **Corollary 3.2** (`corollary_3_2_regseq`): specializes Theorem 1.1 to `G = gradedKoszulIdealRes`.
  - **Corollary 3.3** (`corollary_3_3_weak`, `corollary_3_3_weak_le_two_c_add_one`, `corollary_3_3_weak_le_five`): specializes Theorem 1.1 to `M = S/I` and `J = I`, and for `p ≤ 5` proves minimal graded Nakayama vanishing, UFD homogeneous divisor factorization (`isHomogeneous_of_dvd_isHomogeneous`), height-at-least-2 for coprime generators (`height_ge_two_of_no_common_irreducible`), and shifted resolution transfer `I = f I'`.
- `McCulloughShift/Paper/Statements.lean`: clean public re-exports of all 8 compared theorems using only `McCulloughShift.Defs.GradedFree` and Mathlib.
- `McCulloughShift/Paper/Examples.lean`: compiled non-vacuous witnesses for `I = (x₀², x₁²)` in `ℚ[x₀, x₁]` (`n = 2, q = 2`) and in `ℚ[x₀, x₁, x₂]` (`n = 3, q = 2 < n`, cutting by the 2-plane `x₂ = 0`), instantiating `LinearSectionData`, `HasLinearSection`, `IdealFreeRes`, and the main theorems.

## 3. Explicit Inputs and Proof-Path Note

- **No custom axioms:** all 8 compared theorems depend only on Lean's three standard axioms.
- **Explicit typed hypotheses:** `HasLinearSection k n J q` encodes classical prime avoidance / Noether normalization over an infinite field extension (used in `theorem_1_1_last`, `corollary_3_2_regseq`, `corollary_3_3_weak`, `corollary_3_3_weak_le_two_c_add_one`, and `corollary_3_3_weak_le_five`), and finite minimal graded free resolutions `F` and `G` are passed directly as input structures.
- **Alternate argument note:** in Section 2 of version 1 of the paper, Lemma 2.1 is proved both by citing Hochster's canonical element theorem and by a short self-contained descending dual-Koszul homotopy proof. The Lean formalization implements the self-contained dual-Koszul homotopy proof directly, so Hochster's canonical element theorem is not needed as an input. Likewise, `q ≤ p` in Theorem 1.1 is deduced directly from Lemma 2.1 without assuming the Auslander–Buchsbaum formula.

## 4. Verification Files

- `McCulloughShiftChallenge.lean` and `McCulloughShiftSolution.lean`: the challenge declarations (with open `sorry` bodies) and solution module compared by Comparator using `comparator.json`.
- `PrintAxioms.lean`: prints the axioms used by each of the 8 compared theorems.
- `CLAIM_MAP.tsv`: row-by-row mapping from version 1 labels to Lean declarations.
- **Checkers run on this tree:** Lean 4 (`v4.37.1`) built and verified the library; Comparator verified that the 8 proved theorems in `McCulloughShiftSolution` match the declarations in `McCulloughShiftChallenge.lean` and use only Lean's three standard axioms; the independent proof checker `nanoda` (both bundled `0.4.31` and standalone `0.4.32`) and `con-ron` verified the exported solution proofs.
