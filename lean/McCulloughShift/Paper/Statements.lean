-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import McCulloughShift.Defs.GradedFree
public import McCulloughShift.Proofs.Detect
public import McCulloughShift.Proofs.ActionLift
public import McCulloughShift.Proofs.Consequences

/-!
# Public Statements of Paper Version 1

This module re-exports all numbered theorems, lemmas, and corollaries of version 1 of the paper
using only definitions from `McCulloughShift.Defs.GradedFree` and Mathlib:
- `theorem_1_1_last`: Theorem 1.1 (`T_p(M) ≤ T_{p - q}(M) + T_q(S / J)` and `q ≤ p`),
- `lemma_2_1_detect`: Lemma 2.1 (`η_q ⊗_S R / (y₁, ..., y_q) ≠ 0`),
- `corollary_3_1_multiplicity` and `corollary_3_1_multiplicity_eq`: Corollary 3.1
  (degreewise Betti bound and equality-case top-shift multiplicity product bound),
- `corollary_3_2_regseq`: Corollary 3.2 (regular-sequence shift bound, McCullough Conjecture 7.6),
- `corollary_3_3_weak`, `corollary_3_3_weak_le_two_c_add_one`, and `corollary_3_3_weak_le_five`:
  Corollary 3.3 (weak convexity for `min(i, p - i) ≤ c`, for `p ≤ 2c + 1`, and for `p ≤ 5`).
-/

@[expose] public section
noncomputable section

namespace McCulloughShift

/-- **Theorem 1.1 (last maximal graded shift bound):**
Let `k` be a field, `S = Poly k n = k[x₁, ..., xₙ]`, `M` an `S`-module, `J ≤ Module.annihilator S M`
an ideal, `F : GradedFreeResolution M` a minimal (`F.IsMinimal`) graded free resolution of length
`p` (`F.HasLength p`), `G : IdealFreeRes k n J` a graded free resolution of `S / J` with
`G₀ = S(-0)`, and `q : ℕ` satisfying `q = 0 ∨ HasLinearSection k n J q`.
Then `q ≤ p` and `F.maxShiftAt p ≤ F.maxShiftAt (p - q) + G.maxShiftAt q` in `WithBot ℤ`. -/
theorem theorem_1_1_last {k : Type*} [Field k] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module (Poly k n) M]
    {J : Ideal (Poly k n)} (hJ : J ≤ Module.annihilator (Poly k n) M)
    (F : GradedFreeResolution (k := k) (n := n) M) (hF_min : F.IsMinimal)
    {p : ℕ} (hF_len : F.HasLength p)
    (G : IdealFreeRes k n J)
    (q : ℕ) (hsec : q = 0 ∨ HasLinearSection k n J q) :
    q ≤ p ∧ F.maxShiftAt p ≤ F.maxShiftAt (p - q) + G.maxShiftAt q :=
  theorem_last hJ F hF_min hF_len G q hsec

/-- **Lemma 2.1 (nonvanishing on a linear section):**
Let `k` be a field, `n q : ℕ` with `1 ≤ q`, `J : Ideal (Poly k n)`, `G : IdealFreeRes k n J`
a graded free resolution of `S / J` with `G₀ = S(-0)`, `P : GradedFreeComplex k n` a minimal
(`P.IsMinimal`) complex of finite graded free `S`-modules, `δ : ℤ`, `η : GradedChainMap G P δ`
a homogeneous chain map whose degree-0 matrix has some entry with nonzero constant coefficient
(sending `1 ∈ G₀` to a nonzero vector modulo `𝔪 P₀`), and `sec : LinearSectionData k n J q`
a linear `q`-plane section over a field extension `K / k` with homogeneous `R`-regular sequence
`y₁, ..., y_q ∈ J_K R` of positive degrees.
Then `η_q ⊗_S R / (y₁, ..., y_q) ≠ 0` (`mapModSectionNonzero η sec`). -/
theorem lemma_2_1_detect {k : Type*} [Field k] {n q : ℕ} (hq : 1 ≤ q)
    {J : Ideal (Poly k n)}
    (G : IdealFreeRes k n J)
    (P : GradedFreeComplex k n) (hP_min : P.IsMinimal)
    {δ : ℤ} (η : GradedChainMap G.toGradedFreeComplex P δ)
    (hη0 : ∃ b₀ : (P.term 0).Idx,
      MvPolynomial.constantCoeff
        (η.f 0 b₀ (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ())) ≠ 0)
    (sec : LinearSectionData k n J q) :
    mapModSectionNonzero η sec :=
  lemma_detect hq G P hP_min η hη0 sec

/-- **Corollary 3.1 (degreewise bound on terminal Betti numbers):**
Let `k` be a field, `n p q : ℕ` with `1 ≤ q`, `M` an `S`-module, `J ≤ Module.annihilator S M`,
`F : GradedFreeResolution M` minimal (`F.IsMinimal`) of length `p` (`F.HasLength p`),
`G : IdealFreeRes k n J`, `sec : LinearSectionData k n J q` a linear `q`-plane section with
Artinian quotient `B = R / (y₁, ..., y_q)`, and `d : ℤ`.
Then `F.betti p d ≤ ∑_u ∑_v G.betti q u * F.betti (p - q) v * dim_K B_{u + v - d}`,
summed over the finite sets of shifts occurring in `G.term q` and `F.term (p - q)`. -/
theorem corollary_3_1_multiplicity {k : Type*} [Field k] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module (Poly k n) M]
    {J : Ideal (Poly k n)} (hJ : J ≤ Module.annihilator (Poly k n) M)
    (F : GradedFreeResolution (k := k) (n := n) M) (hF_min : F.IsMinimal)
    {p : ℕ} (hF_len : F.HasLength p)
    (G : IdealFreeRes k n J)
    {q : ℕ} (hq : 1 ≤ q)
    (sec : LinearSectionData k n J q)
    (d : ℤ) :
    F.betti p d ≤
      ∑ u ∈ Finset.image (G.term q).shift Finset.univ,
        ∑ v ∈ Finset.image (F.term (p - q)).shift Finset.univ,
          G.betti q u * F.betti (p - q) v *
            Module.finrank sec.K (sec.quotGradedPiece (u + v - d)) :=
  corollary_multiplicity hJ F hF_min hF_len G hq sec d

/-- **Corollary 3.1 (equality-case top-shift multiplicity product bound):**
Under the hypotheses of `corollary_3_1_multiplicity`, if `G.maxShiftAt q = u₀` and
`F.maxShiftAt (p - q) = v₀` for integers `u₀ v₀ : ℤ`, then
`F.betti p (u₀ + v₀) ≤ G.betti q u₀ * F.betti (p - q) v₀`.
In particular, when `F.maxShiftAt p = u₀ + v₀`, the multiplicity of the largest shift at `p`
is at most the product of the multiplicities at `q` and `p - q`. -/
theorem corollary_3_1_multiplicity_eq {k : Type*} [Field k] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module (Poly k n) M]
    {J : Ideal (Poly k n)} (hJ : J ≤ Module.annihilator (Poly k n) M)
    (F : GradedFreeResolution (k := k) (n := n) M) (hF_min : F.IsMinimal)
    {p : ℕ} (hF_len : F.HasLength p)
    (G : IdealFreeRes k n J)
    {q : ℕ} (hq : 1 ≤ q)
    (sec : LinearSectionData k n J q)
    {u₀ v₀ : ℤ}
    (hu₀ : G.maxShiftAt q = (u₀ : WithBot ℤ))
    (hv₀ : F.maxShiftAt (p - q) = (v₀ : WithBot ℤ)) :
    F.betti p (u₀ + v₀) ≤ G.betti q u₀ * F.betti (p - q) v₀ :=
  corollary_multiplicity_eq hJ F hF_min hF_len G hq sec hu₀ hv₀

/-- **Corollary 3.2 (regular-sequence shift bound):**
Let `k` be a field, `n p q : ℕ`, `M` an `S`-module, `F : GradedFreeResolution M` minimal
(`F.IsMinimal`) of length `p` (`F.HasLength p`), `f : Fin q → Poly k n` a weakly `S`-regular
sequence (`IsWeaklyRegular`) of homogeneous polynomials of degrees `degF : Fin q → ℕ` lying in
`Module.annihilator S M`, and suppose `q = 0 ∨ HasLinearSection k n (Ideal.ofList (List.ofFn f)) q`.
Then `q ≤ p` and `F.maxShiftAt p ≤ F.maxShiftAt (p - q) + ∑ j, degF j` in `WithBot ℤ`. -/
theorem corollary_3_2_regseq {k : Type*} [Field k] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module (Poly k n) M]
    (F : GradedFreeResolution (k := k) (n := n) M) (hF_min : F.IsMinimal)
    {p : ℕ} (hF_len : F.HasLength p)
    {q : ℕ} (f : Fin q → Poly k n) (degF : Fin q → ℕ)
    (hhom : ∀ j, (f j).IsHomogeneous (degF j))
    (hmem : ∀ j, f j ∈ Module.annihilator (Poly k n) M)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Poly k n) (List.ofFn f))
    (hsec : q = 0 ∨ HasLinearSection k n (Ideal.ofList (List.ofFn f)) q) :
    q ≤ p ∧ F.maxShiftAt p ≤ F.maxShiftAt (p - q) + WithBot.some (∑ j : Fin q, (degF j : ℤ)) :=
  corollary_regseq F hF_min hF_len f degF hhom hmem hreg hsec

/-- **Corollary 3.3 (weak convexity for a single split `min(i, p - i)`):**
Let `k` be a field, `n p i : ℕ` with `i ≤ p`, `I : Ideal (Poly k n)`, `G : IdealFreeRes k n I`
a minimal (`G.IsMinimal`) graded free resolution of `S / I` of length `p` (`G.HasLength p`),
and suppose `min i (p - i) = 0 ∨ HasLinearSection k n I (min i (p - i))`.
Then `G.maxShiftAt p ≤ G.maxShiftAt i + G.maxShiftAt (p - i)` in `WithBot ℤ`. -/
theorem corollary_3_3_weak {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (Poly k n)}
    (G : IdealFreeRes k n I) (hG_min : G.IsMinimal)
    {p : ℕ} (hG_len : G.HasLength p)
    {i : ℕ} (hi : i ≤ p)
    (hsec : min i (p - i) = 0 ∨ HasLinearSection k n I (min i (p - i))) :
    G.maxShiftAt p ≤ G.maxShiftAt i + G.maxShiftAt (p - i) :=
  corollary_weak G hG_min hG_len hi hsec

/-- **Corollary 3.3 (all splits when `p ≤ 2c + 1`):**
Let `k` be a field, `n p c : ℕ` with `p ≤ 2 * c + 1`, `I : Ideal (Poly k n)`,
`G : IdealFreeRes k n I` minimal (`G.IsMinimal`) of length `p` (`G.HasLength p`),
and suppose every `q` with `1 ≤ q ≤ c` admits `HasLinearSection k n I q`.
Then `G.maxShiftAt p ≤ G.maxShiftAt i + G.maxShiftAt (p - i)` for every `i ≤ p`. -/
theorem corollary_3_3_weak_le_two_c_add_one {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (Poly k n)}
    (G : IdealFreeRes k n I) (hG_min : G.IsMinimal)
    {p c : ℕ} (hG_len : G.HasLength p) (hp : p ≤ 2 * c + 1)
    (hsec : ∀ q : ℕ, 1 ≤ q → q ≤ c → HasLinearSection k n I q) :
    ∀ i, i ≤ p → G.maxShiftAt p ≤ G.maxShiftAt i + G.maxShiftAt (p - i) :=
  corollary_weak_le_two_c_add_one G hG_min hG_len hp hsec

/-- **Corollary 3.3 (all splits when `p ≤ 5`, via homogeneous gcd extraction):**
Let `k` be a field, `n p : ℕ` with `p ≤ 5`, `I : Ideal (Poly k n)` a proper ideal (`I ≠ ⊤`),
`G : IdealFreeRes k n I` minimal (`G.IsMinimal`) of length `p` (`G.HasLength p`), and assume
that every proper ideal `J ≠ ⊤` of `Poly k n` admits `HasLinearSection k n J q` for every
`1 ≤ q` with `(q : ℕ∞) ≤ J.height`.
Then `G.maxShiftAt p ≤ G.maxShiftAt i + G.maxShiftAt (p - i)` for every `i ≤ p`. -/
theorem corollary_3_3_weak_le_five {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (Poly k n)} (hI_ne_top : I ≠ ⊤)
    (G : IdealFreeRes k n I) (hG_min : G.IsMinimal)
    {p : ℕ} (hG_len : G.HasLength p) (hp : p ≤ 5)
    (hsec_all : ∀ (J : Ideal (Poly k n)), J ≠ ⊤ →
      ∀ q : ℕ, 1 ≤ q → (q : ℕ∞) ≤ J.height → HasLinearSection k n J q) :
    ∀ i, i ≤ p → G.maxShiftAt p ≤ G.maxShiftAt i + G.maxShiftAt (p - i) :=
  corollary_weak_le_five hI_ne_top G hG_min hG_len hp hsec_all

end McCulloughShift
