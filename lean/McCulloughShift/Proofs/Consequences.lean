-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import McCulloughShift.Proofs.ActionLift
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Corollaries 3.1, 3.2, and 3.3

This file proves all three corollaries in Section 3 of version 1 of the paper:
1. **Corollary 3.1 (`corollary_multiplicity`, `corollary_multiplicity_eq`):**
   Degreewise bound `β_{p, d}(M) ≤ ∑_{u, v} β_{q, u}(S / J) β_{p - q, v}(M) dim_K B_{u + v - d}`
   and equality-case top-shift multiplicity product bound
   `β_{p, T_p(M)}(M) ≤ β_{q, T_q(S/J)}(S/J) · β_{p-q, T_{p-q}(M)}(M)`, proved unconditionally
   from Lemma 2.1 via `K`-linear injectivity.
2. **Corollary 3.2 (`corollary_regseq`):**
   For a homogeneous `S`-regular sequence `f₁, ..., f_q ∈ Ann_S(M)` of positive degrees
   `d₁, ..., d_q`, `T_p(M) ≤ T_{p - q}(M) + ∑ d_j` (McCullough Conjecture 7.6).
3. **Corollary 3.3 (`corollary_weak`, `corollary_weak_le_two_c_add_one`, `corollary_weak_le_five`):**
   Weak convexity `T_p(S/I) ≤ T_i(S/I) + T_{p-i}(S/I)` for `min(i, p - i) ≤ ht I`, all splits for
   `p ≤ 2c + 1`, and all splits for `p ≤ 5` via UFD homogeneous gcd extraction `I = f I'`,
   minimal Nakayama, height `≥ 2` in a UFD, and the shifted minimal resolution `G'`.
-/

@[expose] public section
noncomputable section

namespace McCulloughShift

section Corollary3

variable {k : Type*} [Field k] {n : ℕ}

/-- Base change of a `GradedFreeMod` along a field extension `ι : k →+* K` (same index and shifts). -/
def GradedFreeMod.baseChange (K : Type*) [Field K] (V : GradedFreeMod k n) : GradedFreeMod K n where
  Idx := V.Idx
  shift := V.shift

@[simp] lemma GradedFreeMod.baseChange_Idx (K : Type*) [Field K] (V : GradedFreeMod k n) :
    (V.baseChange K).Idx = V.Idx := rfl

@[simp] lemma GradedFreeMod.baseChange_shift (K : Type*) [Field K] (V : GradedFreeMod k n) :
    (V.baseChange K).shift = V.shift := rfl

/-- Base change of a `GradedFreeComplex` along `ι : k →+* K`. -/
def GradedFreeComplex.baseChange {K : Type*} [Field K] (ι : k →+* K)
    (C : GradedFreeComplex k n) : GradedFreeComplex K n where
  term i := (C.term i).baseChange K
  d i := (C.d i).map (MvPolynomial.map ι)
  d_homog i := by
    intro r c
    have h := C.d_homog i r c
    change PolyHomogInt (MvPolynomial.map ι (C.d i r c)) ((C.term (i + 1)).shift c - (C.term i).shift r + 0)
    unfold PolyHomogInt at h ⊢
    by_cases h0 : 0 ≤ (C.term (i + 1)).shift c - (C.term i).shift r + 0
    · simp only [h0, ↓reduceIte] at h ⊢
      exact h.map ι
    · simp only [h0, ↓reduceIte] at h ⊢
      simp [h]
  d_sq i := by
    change (C.d i).map (MvPolynomial.map ι) * (C.d (i + 1)).map (MvPolynomial.map ι) = 0
    rw [← Matrix.map_mul, C.d_sq i, Matrix.map_zero _ (map_zero _)]

lemma GradedFreeComplex.baseChange_isMinimal {K : Type*} [Field K] (ι : k →+* K)
    (C : GradedFreeComplex k n) (hC : C.IsMinimal) :
    (C.baseChange ι).IsMinimal := by
  intro i r c
  change MvPolynomial.constantCoeff (MvPolynomial.map ι (C.d i r c)) = 0
  rw [MvPolynomial.constantCoeff_map, hC i r c, map_zero]

/-- Base change of an `IdealFreeRes k n J` along `ι : k →+* K`. -/
def IdealFreeRes.baseChange {K : Type*} [Field K] (ι : k →+* K)
    {J : Ideal (Poly k n)} (G : IdealFreeRes k n J) :
    IdealFreeRes K n (J.map (MvPolynomial.map ι)) where
  toGradedFreeComplex := G.toGradedFreeComplex.baseChange ι
  term_zero := by
    change (G.term 0).baseChange K = GradedFreeMod.single 0
    rw [G.term_zero]; rfl
  exact_pos := fun i v hv => baseChange_exactPos ι G.toGradedFreeComplex G.exact_pos i v hv
  image_d0 := by
    intro f
    constructor
    · intro hf
      obtain ⟨v, hv⟩ := baseChange_imD0_subset ι G f hf
      refine ⟨v, ?_⟩
      exact hv
    · rintro ⟨v, hv⟩
      rw [← hv]
      change ((G.d 0).map (MvPolynomial.map ι)).mulVec v
          (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()) ∈ J.map (MvPolynomial.map ι)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      apply Ideal.sum_mem
      intro c _
      apply Ideal.mul_mem_right
      apply Ideal.mem_map_of_mem
      rw [G.image_d0]
      refine ⟨Pi.single c 1, ?_⟩
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Reinterpret a `LinearSectionData k n J q` over its own extension field `sec.K`. -/
def LinearSectionData.overK {q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) :
    LinearSectionData sec.K n (J.map (MvPolynomial.map sec.ι)) q where
  K := sec.K
  ι := RingHom.id sec.K
  π := sec.π
  π_linear := sec.π_linear
  π_surj := sec.π_surj
  y := sec.y
  degY := sec.degY
  degY_pos := sec.degY_pos
  y_homog := sec.y_homog
  y_mem := by
    intro j
    have hmap : MvPolynomial.map (RingHom.id sec.K) = RingHom.id (Poly sec.K n) := by
      ext <;> simp
    rw [hmap, Ideal.map_id]
    exact sec.y_mem j
  y_reg := sec.y_reg

/-- Finite-dimensionality of the degree-`t` homogeneous piece of `K[t₁, ..., t_q]`. -/
lemma finite_homogeneousSubmodule (K : Type*) [Field K] (q t : ℕ) :
    Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin q) K t) := by
  classical
  -- Map `(Fin q → Fin (t + 1))` onto all exponent vectors of degree `t`
  let S : Finset (Fin q →₀ ℕ) :=
    (Finset.univ : Finset (Fin q → Fin (t + 1))).image
      (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i).val))
  let gens : Finset (Poly K q) :=
    (S.filter fun m => m.degree = t).image fun m => MvPolynomial.monomial m (1 : K)
  have hle : MvPolynomial.homogeneousSubmodule (Fin q) K t ≤ Submodule.span K (gens : Set (Poly K q)) := by
    intro f hf
    rw [MvPolynomial.mem_homogeneousSubmodule] at hf
    rw [f.as_sum]
    apply Submodule.sum_mem
    intro m hm
    have hdeg : m.degree = t := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hm) (hf.coeff_eq_zero hne)
    have hm_le : ∀ i : Fin q, m i < t + 1 := by
      intro i
      have h1 : m i ≤ m.degree := by
        rw [Finsupp.degree]
        by_cases h0 : m i = 0
        · rw [h0]; exact Nat.zero_le _
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
      omega
    have hmS : m ∈ S := by
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨m i, hm_le i⟩, Finset.mem_univ _, ?_⟩
      ext i; simp
    have hmon_mem : MvPolynomial.monomial m (1 : K) ∈ (gens : Set (Poly K q)) := by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨m, Finset.mem_filter.mpr ⟨hmS, hdeg⟩, rfl⟩
    have heq : MvPolynomial.monomial m (f.coeff m) =
        (f.coeff m) • MvPolynomial.monomial m (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmon_mem)
  have hfin_span : Module.Finite K (Submodule.span K (gens : Set (Poly K q))) :=
    Module.Finite.span_of_finite K gens.finite_toSet
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

lemma LinearSectionData.finite_quotGradedPiece {q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) (t : ℤ) :
    Module.Finite sec.K (sec.quotGradedPiece t) := by
  by_cases h : 0 ≤ t
  · have heq : sec.quotGradedPiece t =
        Submodule.map (Ideal.Quotient.mkₐ sec.K (Ideal.ofList (List.ofFn sec.y))).toLinearMap
          (MvPolynomial.homogeneousSubmodule (Fin q) sec.K t.toNat) := by
      unfold LinearSectionData.quotGradedPiece; simp only [h, ↓reduceIte]
    rw [heq]
    have : Module.Finite sec.K (MvPolynomial.homogeneousSubmodule (Fin q) sec.K t.toNat) :=
      finite_homogeneousSubmodule sec.K q t.toNat
    exact Module.Finite.map _ _
  · have heq : sec.quotGradedPiece t = ⊥ := by
      unfold LinearSectionData.quotGradedPiece; simp only [h, ↓reduceIte]
    rw [heq]
    infer_instance

lemma LinearSectionData.finrank_quotGradedPiece_neg {q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) {t : ℤ} (ht : t < 0) :
    Module.finrank sec.K (sec.quotGradedPiece t) = 0 := by
  have hnot : ¬(0 ≤ t) := not_le.mpr ht
  have heq : sec.quotGradedPiece t = ⊥ := by
    unfold LinearSectionData.quotGradedPiece; simp only [hnot, ↓reduceIte]
  rw [heq]
  exact finrank_bot sec.K sec.quotRing

lemma LinearSectionData.finrank_quotGradedPiece_zero_le_one {q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) :
    Module.finrank sec.K (sec.quotGradedPiece 0) ≤ 1 := by
  have hle : sec.quotGradedPiece 0 ≤ Submodule.span sec.K ({(1 : sec.quotRing)} : Set sec.quotRing) := by
    unfold LinearSectionData.quotGradedPiece
    simp only [le_refl, ↓reduceIte]
    rintro x ⟨p, hp, rfl⟩
    change p ∈ MvPolynomial.homogeneousSubmodule (Fin q) sec.K 0 at hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    have hp0 : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [MvPolynomial.constantCoeff_eq]
      · have hdeg : m.degree ≠ 0 := by
          intro hd
          apply hm
          ext i
          have hle : m i ≤ m.degree := by
            by_cases h0 : m i = 0
            · rw [h0]; exact Nat.zero_le _
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
          simp only [FunLike.coe_zero, Pi.zero_apply]
          omega
        rw [hp.coeff_eq_zero hdeg, MvPolynomial.coeff_C]
        simp [hm]
    rw [hp0]
    change (Ideal.Quotient.mkₐ sec.K (Ideal.ofList (List.ofFn sec.y)))
        (MvPolynomial.C (MvPolynomial.constantCoeff p)) ∈ _
    have hsmul : (Ideal.Quotient.mkₐ sec.K (Ideal.ofList (List.ofFn sec.y)))
        (MvPolynomial.C (MvPolynomial.constantCoeff p)) =
        (MvPolynomial.constantCoeff p) • (1 : sec.quotRing) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hspan_le : Module.finrank sec.K (Submodule.span sec.K ({(1 : sec.quotRing)} : Set sec.quotRing)) ≤ 1 := by
    have hrange : LinearMap.range (LinearMap.toSpanSingleton sec.K sec.quotRing (1 : sec.quotRing)) =
        Submodule.span sec.K ({(1 : sec.quotRing)} : Set sec.quotRing) :=
      LinearMap.span_singleton_eq_range sec.K sec.quotRing (1 : sec.quotRing) |>.symm
    rw [← hrange]
    exact (LinearMap.finrank_range_le _).trans (by simp [Module.finrank_self])
  exact (Submodule.finrank_mono hle).trans hspan_le

/-- **Corollary 3.1 (`multiplicity`, degreewise bound):**
For every integer `d`, `q ≥ 1`, and linear `q`-plane section `sec : LinearSectionData k n J q`
with Artinian quotient `B = R / (y₁, ..., y_q)`:
`β_{p, d}(M) ≤ ∑_{u, v} β_{q, u}(S / J) · β_{p - q, v}(M) · dim_K B_{u + v - d}`. -/
theorem corollary_multiplicity {M : Type*} [AddCommGroup M] [Module (Poly k n) M]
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
            Module.finrank sec.K (sec.quotGradedPiece (u + v - d)) := by
  classical
  obtain ⟨μ, hμ_hom, hμ0, hμ_leib0, hμ_leibS⟩ := exists_action_lift hJ F G
  set K := sec.K
  set FK := F.toGradedFreeComplex.baseChange sec.ι
  set GK := G.baseChange sec.ι
  set PK' := reversedDual FK p
  let μK : ∀ (r s : ℕ) (a : (GK.term r).Idx),
      Matrix (FK.term (r + s)).Idx (FK.term s).Idx (Poly K n) :=
    fun r s a => (μ r s a).map (MvPolynomial.map sec.ι)
  let DegIdx := { c : (F.term p).Idx // (F.term p).shift c = d }
  let φ : (DegIdx → K) → (FK.term p).Idx → Poly K n := fun v c =>
    if h : (F.term p).shift c = d then MvPolynomial.C (v ⟨c, h⟩) else 0
  have hφ_hom : ∀ (v : DegIdx → K) (c : (FK.term p).Idx),
      PolyHomogInt (φ v c) ((FK.term p).shift c - d) := by
    intro v c
    dsimp [φ]
    split_ifs with h
    · change PolyHomogInt (MvPolynomial.C (v ⟨c, h⟩)) ((F.term p).shift c - d)
      rw [h, sub_self]; exact polyHomogInt_C _
    · exact polyHomogInt_zero _
  have hμK_hom : ∀ r s a,
      IsHomogMat (FK.term s) (FK.term (r + s)) ((GK.term r).shift a) (μK r s a) := by
    intro r s a c b
    have h := hμ_hom r s a c b
    change PolyHomogInt (MvPolynomial.map sec.ι (μ r s a c b))
      ((F.term s).shift b - (F.term (r + s)).shift c + (G.term r).shift a)
    unfold PolyHomogInt at h ⊢
    by_cases h0 : 0 ≤ (F.term s).shift b - (F.term (r + s)).shift c + (G.term r).shift a
    · simp only [h0, ↓reduceIte] at h ⊢; exact h.map sec.ι
    · simp only [h0, ↓reduceIte] at h ⊢; simp [h]
  have hμK_leib0 : ∀ r a,
      FK.d r * μK (r + 1) 0 a = ∑ a' : (GK.term r).Idx, (GK.d r a' a) • μK r 0 a' := by
    intro r a
    let aG : (G.term (r + 1)).Idx := a
    refine Matrix.ext fun x y => ?_
    let xF : (F.term r).Idx := x
    let yF : (F.term 0).Idx := y
    have hxy := congrArg (MvPolynomial.map sec.ι) (congrFun (congrFun (hμ_leib0 r aG) xF) yF)
    change (MvPolynomial.map sec.ι) ((F.d r * μ (r + 1) 0 aG) xF yF) =
      (MvPolynomial.map sec.ι) ((∑ a' : (G.term r).Idx, (G.d r a' aG) • μ r 0 a') xF yF) at hxy
    rw [Matrix.mul_apply, Matrix.sum_apply, map_sum, map_sum] at hxy
    rw [Matrix.mul_apply, Matrix.sum_apply]
    change ∑ j : (F.term (r + 1)).Idx,
        (MvPolynomial.map sec.ι) (F.d r xF j) * (MvPolynomial.map sec.ι) (μ (r + 1) 0 aG j yF) =
      ∑ a' : (G.term r).Idx,
        (MvPolynomial.map sec.ι) (G.d r a' aG) * (MvPolynomial.map sec.ι) (μ r 0 a' xF yF)
    simpa [Matrix.smul_apply, smul_eq_mul, map_mul] using hxy
  have hμK_leibS : ∀ r s a,
      FK.d (r + s + 1) * FK.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega)
          (μK (r + 1) (s + 1) a) =
      (∑ a' : (GK.term r).Idx, (GK.d r a' a) •
        FK.castRows (show r + (s + 1) = r + s + 1 by omega) (μK r (s + 1) a')) +
      ((-1 : Poly K n) ^ (r + 1)) •
        (FK.castRows (show r + 1 + s = r + s + 1 by omega) (μK (r + 1) s a) * FK.d s) := by
    intro r s a
    let aG : (G.term (r + 1)).Idx := a
    have hcast_eq : ∀ {i j : ℕ} {β : Type} (hij : i = j)
        (A : Matrix (F.term i).Idx β (Poly k n)) (r₀ : (F.term j).Idx) (c₀ : β),
        (MvPolynomial.map sec.ι) ((F.castRows hij A) r₀ c₀) =
          (FK.castRows hij (A.map (MvPolynomial.map sec.ι))) r₀ c₀ := by
      intro i j β hij A r₀ c₀; subst hij; rfl
    refine Matrix.ext fun x y => ?_
    let xF : (F.term (r + s + 1)).Idx := x
    let yF : (F.term (s + 1)).Idx := y
    have hxy := congrArg (MvPolynomial.map sec.ι) (congrFun (congrFun (hμ_leibS r s aG) xF) yF)
    change (MvPolynomial.map sec.ι)
        ((F.d (r + s + 1) * F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega)
          (μ (r + 1) (s + 1) aG)) xF yF) =
      (MvPolynomial.map sec.ι)
        (((∑ a' : (G.term r).Idx, (G.d r a' aG) •
          F.castRows (show r + (s + 1) = r + s + 1 by omega) (μ r (s + 1) a')) +
        ((-1 : Poly k n) ^ (r + 1)) •
          (F.castRows (show r + 1 + s = r + s + 1 by omega) (μ (r + 1) s aG) * F.d s)) xF yF) at hxy
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply] at hxy
    simp only [smul_eq_mul, map_add, map_sum, map_mul, map_pow, map_neg, map_one, Matrix.smul_apply] at hxy
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
    change ∑ z : (F.term (r + s + 1 + 1)).Idx,
        (MvPolynomial.map sec.ι) (F.d (r + s + 1) xF z) *
          (FK.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) (μK (r + 1) (s + 1) a)) z yF =
      (∑ a' : (G.term r).Idx, (MvPolynomial.map sec.ι) (G.d r a' aG) *
        (FK.castRows (show r + (s + 1) = r + s + 1 by omega) (μK r (s + 1) a')) xF yF) +
      ((-1 : Poly K n) ^ (r + 1)) *
        ∑ z : (F.term s).Idx,
          (FK.castRows (show r + 1 + s = r + s + 1 by omega) (μK (r + 1) s a)) xF z *
            (MvPolynomial.map sec.ι) (F.d s z yF)
    trans ∑ z : (F.term (r + s + 1 + 1)).Idx,
        (MvPolynomial.map sec.ι) (F.d (r + s + 1) xF z) *
          (MvPolynomial.map sec.ι)
            (F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) (μ (r + 1) (s + 1) aG) z yF)
    · apply Finset.sum_congr rfl; intro z _
      dsimp only [μK]
      rw [hcast_eq (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) (μ (r + 1) (s + 1) aG) z yF]
      rfl
    · rw [hxy]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro a' _
        dsimp only [μK]
        rw [hcast_eq (show r + (s + 1) = r + s + 1 by omega) (μ r (s + 1) a') xF yF]
        rfl
      · refine congrArg ((-1 : Poly K n) ^ (r + 1) * ·) ?_
        apply Finset.sum_congr rfl; intro z _
        dsimp only [μK]
        rw [hcast_eq (show r + 1 + s = r + s + 1 by omega) (μ (r + 1) s aG) xF z]
        rfl
  have hFK_len : FK.HasLength p := hF_len
  let η : (DegIdx → K) → GradedChainMap GK.toGradedFreeComplex PK' (-d) := fun v =>
    comparisonChainMapOfComplex FK GK.toGradedFreeComplex hFK_len μK hμK_hom hμK_leib0 hμK_leibS
      d (φ v) (hφ_hom v)
  let quotHomK : Poly K n →+* sec.quotRing :=
    (Ideal.Quotient.mk (Ideal.ofList (List.ofFn sec.y))).comp sec.π
  have hquotHomK_eq : ∀ f : Poly K n, sec.overK.quotHom f = quotHomK f := fun f => by
    have hmap : MvPolynomial.map (RingHom.id K) f = f := by simpa using MvPolynomial.map_id f
    change (Ideal.Quotient.mk (Ideal.ofList (List.ofFn sec.y))) (sec.π (MvPolynomial.map (RingHom.id K) f)) = _
    rw [hmap]; rfl
  let Target := (p_ra : (PK'.term q).Idx × (GK.term q).Idx) →
    sec.quotGradedPiece ((G.term q).shift p_ra.2 + (F.term (p - q)).shift p_ra.1.2 - d)
  have hentry_mem : ∀ (v : DegIdx → K) (r : (PK'.term q).Idx) (a : (GK.term q).Idx),
      quotHomK ((η v).f q r a) ∈
        sec.quotGradedPiece ((G.term q).shift a + (F.term (p - q)).shift r.2 - d) := by
    intro v r a
    have hhom := (η v).f_homog q r a
    have hdeg : (GK.term q).shift a - (PK'.term q).shift r + (-d) =
        (G.term q).shift a + (F.term (p - q)).shift r.2 - d := by
      change (G.term q).shift a - (-(F.term (p - q)).shift r.2) + -d = _
      ring
    rw [hdeg] at hhom
    unfold PolyHomogInt at hhom
    unfold LinearSectionData.quotGradedPiece
    by_cases h0 : 0 ≤ (G.term q).shift a + (F.term (p - q)).shift r.2 - d
    · simp only [h0, ↓reduceIte] at hhom ⊢
      refine ⟨sec.π ((η v).f q r a), ?_, rfl⟩
      change sec.π ((η v).f q r a) ∈ MvPolynomial.homogeneousSubmodule (Fin q) sec.K _
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact sec.pi_isHomogeneous hhom
    · simp only [h0, ↓reduceIte] at hhom ⊢
      rw [hhom, map_zero]
      exact Submodule.zero_mem _
  let Ψ : (DegIdx → K) →ₗ[K] Target :=
    { toFun := fun v p_ra => ⟨quotHomK ((η v).f q p_ra.1 p_ra.2), hentry_mem v p_ra.1 p_ra.2⟩
      map_add' := fun v₁ v₂ => by
        ext ⟨r, a⟩
        change quotHomK ((η (v₁ + v₂)).f q r a) =
          quotHomK ((η v₁).f q r a) + quotHomK ((η v₂).f q r a)
        rw [← map_add]
        congr 1
        simp only [η, comparisonChainMapOfComplex, Matrix.of_apply, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; apply Finset.sum_congr rfl; intro c _
        dsimp [φ]
        split_ifs <;> simp [add_mul]
      map_smul' := fun s v => by
        ext ⟨r, a⟩
        change quotHomK ((η (s • v)).f q r a) = s • quotHomK ((η v).f q r a)
        have hsmul : quotHomK ((η (s • v)).f q r a) =
            quotHomK (MvPolynomial.C s * (η v).f q r a) := by
          congr 1
          simp only [η, comparisonChainMapOfComplex, Matrix.of_apply]
          have hpull : MvPolynomial.C s * ((-1 : Poly K n) ^ (q * (q - 1) / 2) *
              ∑ c : (FK.term p).Idx, φ v c *
                μK q (p - q) a (FK.castIdx (show p = q + (p - q) by have := r.1.down; omega) c) r.2) =
              (-1 : Poly K n) ^ (q * (q - 1) / 2) *
              ∑ c : (FK.term p).Idx, (MvPolynomial.C s * φ v c) *
                μK q (p - q) a (FK.castIdx (show p = q + (p - q) by have := r.1.down; omega) c) r.2 := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro c _; ring
          rw [hpull]
          congr 1; apply Finset.sum_congr rfl; intro c _
          dsimp [φ]
          split_ifs <;> simp [map_mul]
        rw [hsmul, map_mul]
        have hC : quotHomK (MvPolynomial.C s) = algebraMap K sec.quotRing s := by
          change (Ideal.Quotient.mk (Ideal.ofList (List.ofFn sec.y))) (sec.π (MvPolynomial.C s)) = _
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
          rfl
        rw [hC]
        exact (Algebra.smul_def s _).symm }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hex : ∃ c₀ : DegIdx, v c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨⟨c₀, hc₀⟩, hvc₀⟩ := hex
    have hη0 : ∃ b₀ : (PK'.term 0).Idx,
        MvPolynomial.constantCoeff
          ((η v).f 0 b₀ (cast (congrArg GradedFreeMod.Idx GK.term_zero.symm) ())) ≠ 0 := by
      refine ⟨(⟨Nat.zero_le p⟩, c₀), ?_⟩
      have hval : (η v).f 0 (⟨Nat.zero_le p⟩, c₀)
          (cast (congrArg GradedFreeMod.Idx GK.term_zero.symm) ()) = MvPolynomial.C (v ⟨c₀, hc₀⟩) := by
        change ((-1 : Poly K n) ^ (0 * (0 - 1) / 2)) *
            ∑ c : (FK.term p).Idx, φ v c *
              (μK 0 (p - 0) (cast (congrArg GradedFreeMod.Idx GK.term_zero.symm) ()))
                (FK.castIdx (show p = 0 + (p - 0) by omega) c) c₀ = MvPolynomial.C (v ⟨c₀, hc₀⟩)
        rw [zero_mul, Nat.zero_div, pow_zero, one_mul]
        have hμK0 : μK 0 p (cast (congrArg GradedFreeMod.Idx GK.term_zero.symm) ()) =
            FK.castRows (Nat.zero_add p).symm
              (1 : Matrix (FK.term p).Idx (FK.term p).Idx (Poly K n)) := by
          let u0 : (G.term 0).Idx := cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()
          change (μ 0 p u0).map (MvPolynomial.map sec.ι) = _
          rw [hμ0 p u0, F.castRows_map]
          have h1map : (1 : Matrix (F.term p).Idx (F.term p).Idx (Poly k n)).map
              (MvPolynomial.map sec.ι) =
              (1 : Matrix (FK.term p).Idx (FK.term p).Idx (Poly K n)) := by
            refine Matrix.ext fun x y => ?_
            change (MvPolynomial.map sec.ι) (if (x : (F.term p).Idx) = (y : (F.term p).Idx) then (1 : Poly k n) else 0) =
              if x = y then (1 : Poly K n) else 0
            by_cases hxy : x = y
            · subst hxy; simp
            · simp [hxy]
          rw [h1map]
          have : ∀ {i j : ℕ} (hij : i = j) (A : Matrix (F.term i).Idx (F.term p).Idx (Poly K n)),
              F.castRows hij A = FK.castRows hij A := fun hij _ => by subst hij; rfl
          exact this (Nat.zero_add p).symm _
        let c₀K : (FK.term p).Idx := c₀
        change ∑ c : (FK.term p).Idx, φ v c *
            (μK 0 p (cast (congrArg GradedFreeMod.Idx GK.term_zero.symm) ()))
              (FK.castIdx (Nat.zero_add p).symm c) c₀K = MvPolynomial.C (v ⟨c₀, hc₀⟩)
        rw [hμK0]
        have hterm : ∀ c : (FK.term p).Idx,
            φ v c * (FK.castRows (Nat.zero_add p).symm
              (1 : Matrix (FK.term p).Idx (FK.term p).Idx (Poly K n)))
              (FK.castIdx (Nat.zero_add p).symm c) c₀K =
            if c = c₀K then MvPolynomial.C (v ⟨c₀, hc₀⟩) else 0 := by
          intro c
          have happly := FK.castRows_apply (Nat.zero_add p).symm
            (1 : Matrix (FK.term p).Idx (FK.term p).Idx (Poly K n))
            (FK.castIdx (Nat.zero_add p).symm c) c₀K
          rw [happly, FK.castIdx_castIdx, FK.castIdx_rfl]
          change φ v c * (if c = c₀K then (1 : Poly K n) else 0) = _
          by_cases hcc : c = c₀K
          · simp [hcc, φ, c₀K, hc₀]
          · simp [hcc]
        exact (Finset.sum_congr rfl fun c _ => hterm c).trans (by simp)
      rw [hval, MvPolynomial.constantCoeff_C]
      exact hvc₀
    have hdet := lemma_detect hq GK PK'
      (reversedDual_isMinimal FK (F.toGradedFreeComplex.baseChange_isMinimal sec.ι hF_min) p)
      (η v) hη0 sec.overK
    apply hdet
    refine Matrix.ext fun r a => ?_
    have hra := congrArg Subtype.val (congrFun hv (r, a))
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at hra
    change sec.overK.quotHom ((η v).f q r a) = 0
    rw [hquotHomK_eq]
    exact hra
  -- Apply `LinearMap.finrank_le_finrank_of_injective`!
  have : ∀ p_ra : (PK'.term q).Idx × (GK.term q).Idx,
      Module.Finite K (sec.quotGradedPiece ((G.term q).shift p_ra.2 + (F.term (p - q)).shift p_ra.1.2 - d)) :=
    fun p_ra => sec.finite_quotGradedPiece _
  have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
  have hdom : Module.finrank K (DegIdx → K) = F.betti p d := by
    rw [Module.finrank_pi, Fintype.card_subtype]
    rfl
  rw [hdom, Module.finrank_pi_fintype] at hle
  -- Bound the RHS sum by grouping over `(u, v)`
  have hrhs : ∑ p_ra : (PK'.term q).Idx × (GK.term q).Idx,
      Module.finrank K (sec.quotGradedPiece ((G.term q).shift p_ra.2 + (F.term (p - q)).shift p_ra.1.2 - d)) ≤
      ∑ u ∈ Finset.image (G.term q).shift Finset.univ,
        ∑ v ∈ Finset.image (F.term (p - q)).shift Finset.univ,
          G.betti q u * F.betti (p - q) v *
            Module.finrank K (sec.quotGradedPiece (u + v - d)) := by
    rw [Fintype.sum_prod_type]
    by_cases hqp : q ≤ p
    · -- `(PK'.term q).Idx = PLift (q ≤ p) × (F.term (p - q)).Idx`
      change ∑ r : PLift (q ≤ p) × (F.term (p - q)).Idx, ∑ a : (G.term q).Idx, _ ≤ _
      rw [Fintype.sum_prod_type]
      have hplift : (Finset.univ : Finset (PLift (q ≤ p))) = {⟨hqp⟩} := by
        ext x; cases x; simp
      rw [hplift, Finset.sum_singleton]
      rw [Finset.sum_comm]
      have hgrp : ∑ a : (G.term q).Idx, ∑ b : (F.term (p - q)).Idx,
          Module.finrank K (sec.quotGradedPiece ((G.term q).shift a + (F.term (p - q)).shift b - d)) =
          ∑ u ∈ Finset.image (G.term q).shift Finset.univ,
            ∑ v ∈ Finset.image (F.term (p - q)).shift Finset.univ,
              G.betti q u * F.betti (p - q) v *
                Module.finrank K (sec.quotGradedPiece (u + v - d)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := (G.term q).shift)
          (t := Finset.image (G.term q).shift Finset.univ)
          (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))]
        apply Finset.sum_congr rfl
        intro u _
        have hinner : ∀ a ∈ Finset.univ.filter (fun x : (G.term q).Idx => (G.term q).shift x = u),
            ∑ b : (F.term (p - q)).Idx,
              Module.finrank K (sec.quotGradedPiece ((G.term q).shift a + (F.term (p - q)).shift b - d)) =
            ∑ v ∈ Finset.image (F.term (p - q)).shift Finset.univ,
              F.betti (p - q) v * Module.finrank K (sec.quotGradedPiece (u + v - d)) := by
          intro a ha
          have hua : (G.term q).shift a = u := (Finset.mem_filter.mp ha).2
          rw [hua]
          rw [← Finset.sum_fiberwise_of_maps_to (g := (F.term (p - q)).shift)
            (t := Finset.image (F.term (p - q)).shift Finset.univ)
            (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b))]
          apply Finset.sum_congr rfl
          intro v _
          have hconst : ∀ b ∈ Finset.univ.filter (fun x : (F.term (p - q)).Idx => (F.term (p - q)).shift x = v),
              Module.finrank K (sec.quotGradedPiece (u + (F.term (p - q)).shift b - d)) =
              Module.finrank K (sec.quotGradedPiece (u + v - d)) := by
            intro b hb; rw [(Finset.mem_filter.mp hb).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
          rfl
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        change G.betti q u * (F.betti (p - q) v * Module.finrank K (sec.quotGradedPiece (u + v - d))) = _
        ring
      exact le_of_eq hgrp
    · -- `¬(q ≤ p)`: `(PK'.term q).Idx` is empty, so LHS is `0`!
      have hemp : IsEmpty (PK'.term q).Idx := ⟨fun r => hqp r.1.down⟩
      rw [Finset.univ_eq_empty_iff.mpr hemp, Finset.sum_empty]
      exact Nat.zero_le _
  exact le_trans hle hrhs

/-- **Corollary 3.1 (`multiplicity`, equality case):**
If `T_p(M) = d`, `T_q(S/J) = u₀`, `T_{p-q}(M) = v₀` with `d = u₀ + v₀`, then
`β_{p, d}(M) ≤ β_{q, u₀}(S / J) · β_{p - q, v₀}(M)`. -/
theorem corollary_multiplicity_eq {M : Type*} [AddCommGroup M] [Module (Poly k n) M]
    {J : Ideal (Poly k n)} (hJ : J ≤ Module.annihilator (Poly k n) M)
    (F : GradedFreeResolution (k := k) (n := n) M) (hF_min : F.IsMinimal)
    {p : ℕ} (hF_len : F.HasLength p)
    (G : IdealFreeRes k n J)
    {q : ℕ} (hq : 1 ≤ q)
    (sec : LinearSectionData k n J q)
    {u₀ v₀ : ℤ}
    (hu₀ : G.maxShiftAt q = (u₀ : WithBot ℤ))
    (hv₀ : F.maxShiftAt (p - q) = (v₀ : WithBot ℤ)) :
    F.betti p (u₀ + v₀) ≤ G.betti q u₀ * F.betti (p - q) v₀ := by
  classical
  have hdeg := corollary_multiplicity hJ F hF_min hF_len G hq sec (u₀ + v₀)
  refine le_trans hdeg ?_
  have hle_u : ∀ u ∈ Finset.image (G.term q).shift Finset.univ, u ≤ u₀ := by
    intro u hu
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    have := (G.term q).le_maxShift a
    change (((G.term q).shift a : ℤ) : WithBot ℤ) ≤ G.maxShiftAt q at this
    rw [hu₀] at this
    exact WithBot.coe_le_coe.mp this
  have hle_v : ∀ v ∈ Finset.image (F.term (p - q)).shift Finset.univ, v ≤ v₀ := by
    intro v hv
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
    have := (F.term (p - q)).le_maxShift b
    change (((F.term (p - q)).shift b : ℤ) : WithBot ℤ) ≤ F.maxShiftAt (p - q) at this
    rw [hv₀] at this
    exact WithBot.coe_le_coe.mp this
  -- Every summand with `(u, v) ≠ (u₀, v₀)` is `0` because `u + v - (u₀ + v₀) < 0`!
  have hterm : ∀ u ∈ Finset.image (G.term q).shift Finset.univ,
      ∑ v ∈ Finset.image (F.term (p - q)).shift Finset.univ,
        G.betti q u * F.betti (p - q) v *
          Module.finrank sec.K (sec.quotGradedPiece (u + v - (u₀ + v₀))) ≤
      if u = u₀ then G.betti q u₀ * F.betti (p - q) v₀ else 0 := by
    intro u hu
    have hu_le := hle_u u hu
    split_ifs with hu_eq
    · subst u
      calc ∑ v ∈ Finset.image (F.term (p - q)).shift Finset.univ,
              G.betti q u₀ * F.betti (p - q) v *
                Module.finrank sec.K (sec.quotGradedPiece (u₀ + v - (u₀ + v₀)))
          ≤ ∑ v ∈ Finset.image (F.term (p - q)).shift Finset.univ,
              if v = v₀ then G.betti q u₀ * F.betti (p - q) v₀ else 0 := by
            apply Finset.sum_le_sum
            intro v hv
            have hv_le := hle_v v hv
            split_ifs with hv_eq
            · subst v
              have h0 : u₀ + v₀ - (u₀ + v₀) = 0 := sub_self _
              rw [h0]
              have h1 := sec.finrank_quotGradedPiece_zero_le_one
              exact Nat.mul_le_mul_left _ h1 |>.trans (by simp)
            · have hlt : u₀ + v - (u₀ + v₀) < 0 := by omega
              rw [sec.finrank_quotGradedPiece_neg hlt, mul_zero]
        _ ≤ G.betti q u₀ * F.betti (p - q) v₀ := by
            rw [Finset.sum_ite_eq']
            split_ifs <;> simp
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro v hv
      have hv_le := hle_v v hv
      have hlt : u + v - (u₀ + v₀) < 0 := by omega
      rw [sec.finrank_quotGradedPiece_neg hlt, mul_zero]
  calc ∑ u ∈ Finset.image (G.term q).shift Finset.univ,
          ∑ v ∈ Finset.image (F.term (p - q)).shift Finset.univ,
            G.betti q u * F.betti (p - q) v *
              Module.finrank sec.K (sec.quotGradedPiece (u + v - (u₀ + v₀)))
      ≤ ∑ u ∈ Finset.image (G.term q).shift Finset.univ,
          if u = u₀ then G.betti q u₀ * F.betti (p - q) v₀ else 0 :=
        Finset.sum_le_sum hterm
    _ ≤ G.betti q u₀ * F.betti (p - q) v₀ := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> simp

end Corollary3

section Corollary4

variable {k : Type*} [Field k] {n : ℕ}

/-- **Corollary 3.2 (`regseq` — McCullough Conjecture 7.6):**
If `f₁, ..., f_q ∈ Ann_S(M)` is a homogeneous `S`-regular sequence of positive degrees `d₁, ..., d_q`,
and `(f₁, ..., f_q)` admits a linear `q`-plane section (for `q ≥ 1`; vacuous for `q = 0`), then
`q ≤ p` and `T_p(M) ≤ T_{p - q}(M) + ∑ j, d_j`. -/
theorem corollary_regseq {M : Type*} [AddCommGroup M] [Module (Poly k n) M]
    (F : GradedFreeResolution (k := k) (n := n) M) (hF_min : F.IsMinimal)
    {p : ℕ} (hF_len : F.HasLength p)
    {q : ℕ} (f : Fin q → Poly k n) (degF : Fin q → ℕ)
    (hhom : ∀ j, (f j).IsHomogeneous (degF j))
    (hmem : ∀ j, f j ∈ Module.annihilator (Poly k n) M)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Poly k n) (List.ofFn f))
    (hsec : q = 0 ∨ HasLinearSection k n (Ideal.ofList (List.ofFn f)) q) :
    q ≤ p ∧ F.maxShiftAt p ≤ F.maxShiftAt (p - q) + WithBot.some (∑ j : Fin q, (degF j : ℤ)) := by
  let G : IdealFreeRes k n (Ideal.ofList (List.ofFn f)) := gradedKoszulIdealRes f degF hhom hreg
  have hJ : Ideal.ofList (List.ofFn f) ≤ Module.annihilator (Poly k n) M := by
    rw [Ideal.ofList, Ideal.span_le]
    intro x hx
    simp only [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hmem j
  have hmain := theorem_last hJ F hF_min hF_len G q hsec
  rw [gradedKoszulIdealRes_maxShiftAt_top f degF hhom hreg] at hmain
  exact hmain

end Corollary4

section Corollary5

variable {k : Type*} [Field k] {n : ℕ}

/-- Every `IdealFreeRes k n I` is canonically a `GradedFreeResolution (Poly k n ⧸ I)`. -/
def IdealFreeRes.toGradedFreeResolution {I : Ideal (Poly k n)} (G : IdealFreeRes k n I) :
    GradedFreeResolution (k := k) (n := n) (Poly k n ⧸ I) where
  toGradedFreeComplex := G.toGradedFreeComplex
  aug :=
    { toFun := fun v => Ideal.Quotient.mk I (v (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()))
      map_add' := fun v₁ v₂ => by simp
      map_smul' := fun r v => by
        show Ideal.Quotient.mk I (r * v (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ())) =
          r • Ideal.Quotient.mk I (v (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()))
        rw [map_mul]; rfl }
  aug_surj := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨fun _ => f, rfl⟩
  exact_zero := by
    set uG : (G.term 0).Idx := cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()
    have hsubG : Subsingleton (G.term 0).Idx := by
      rw [G.term_zero]; change Subsingleton Unit; infer_instance
    ext v
    simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.eq_zero_iff_mem,
      LinearMap.mem_range, Matrix.mulVecLin_apply]
    rw [G.image_d0]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      funext u
      rw [hsubG.elim u uG]
      exact hw
    · rintro ⟨w, hw⟩
      exact ⟨w, congrFun hw uG⟩
  exact_pos := G.exact_pos

lemma le_annihilator_quotient (I : Ideal (Poly k n)) :
    I ≤ Module.annihilator (Poly k n) (Poly k n ⧸ I) := by
  intro f hf
  rw [Module.mem_annihilator]
  intro x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk I (f * g) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right g I hf

/-- **Corollary 3.3 (`weak`, first part):**
For `0 ≤ i ≤ p`, if `q = min i (p - i)` satisfies `q = 0 ∨ HasLinearSection k n I q`, then
`T_p(S / I) ≤ T_i(S / I) + T_{p - i}(S / I)`. -/
theorem corollary_weak {I : Ideal (Poly k n)}
    (G : IdealFreeRes k n I) (hG_min : G.IsMinimal)
    {p : ℕ} (hG_len : G.HasLength p)
    {i : ℕ} (hi : i ≤ p)
    (hsec : min i (p - i) = 0 ∨ HasLinearSection k n I (min i (p - i))) :
    G.maxShiftAt p ≤ G.maxShiftAt i + G.maxShiftAt (p - i) := by
  have hmain := (theorem_last (le_annihilator_quotient I) G.toGradedFreeResolution hG_min hG_len G
    (min i (p - i)) hsec).2
  change G.maxShiftAt p ≤ G.maxShiftAt (p - min i (p - i)) + G.maxShiftAt (min i (p - i)) at hmain
  by_cases h : i ≤ p - i
  · rw [min_eq_left h] at hmain
    rwa [add_comm] at hmain
  · have h' : p - i ≤ i := by omega
    rw [min_eq_right h'] at hmain
    have hsub : p - (p - i) = i := by omega
    rw [hsub] at hmain
    exact hmain

/-- **Corollary 3.3 (`weak`, second part — `p ≤ 2c + 1`):**
If `p ≤ 2 * c + 1` and every `1 ≤ q ≤ c` admits a linear `q`-plane section for `I`, then
`T_p(S / I) ≤ T_i(S / I) + T_{p - i}(S / I)` for ALL `0 ≤ i ≤ p`. -/
theorem corollary_weak_le_two_c_add_one {I : Ideal (Poly k n)}
    (G : IdealFreeRes k n I) (hG_min : G.IsMinimal)
    {p c : ℕ} (hG_len : G.HasLength p) (hp : p ≤ 2 * c + 1)
    (hsec : ∀ q : ℕ, 1 ≤ q → q ≤ c → HasLinearSection k n I q) :
    ∀ i, i ≤ p → G.maxShiftAt p ≤ G.maxShiftAt i + G.maxShiftAt (p - i) := by
  intro i hi
  apply corollary_weak G hG_min hG_len hi
  by_cases h0 : min i (p - i) = 0
  · exact Or.inl h0
  · exact Or.inr (hsec (min i (p - i)) (by omega) (by omega))

/-- Minimal Nakayama for graded free complexes: if `C.d j = 0` (or `(C.term j).Idx` is empty)
and `C` is minimal and exact in positive degrees, then `(C.term (j + 1)).Idx` is empty. -/
private lemma minimal_exact_empty_of_d_zero (C : GradedFreeComplex k n)
    (hmin : C.IsMinimal) (hex : C.ExactPos) (j : ℕ) (hd : C.d j = 0) :
    IsEmpty (C.term (j + 1)).Idx := by
  constructor
  intro a
  have hcyc : (C.d j).mulVec (Pi.single a (1 : Poly k n)) = 0 := by
    rw [hd, Matrix.zero_mulVec]
  obtain ⟨w, hw⟩ := hex j (Pi.single a 1) hcyc
  have ha := congrFun hw a
  simp only [Matrix.mulVec, dotProduct, Pi.single_eq_same] at ha
  have hcc := congrArg MvPolynomial.constantCoeff ha
  rw [map_sum, map_one] at hcc
  have h0 : ∑ x : (C.term (j + 2)).Idx, MvPolynomial.constantCoeff (C.d (j + 1) a x * w x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [map_mul, hmin (j + 1) a x, zero_mul]
  rw [h0] at hcc
  exact zero_ne_one hcc

/-- Minimal Nakayama propagation: if `(C.term j).Idx` is empty for `j ≥ 1`, then `(C.term m).Idx`
is empty for all `m ≥ j`. -/
private lemma minimal_exact_empty_ge (C : GradedFreeComplex k n)
    (hmin : C.IsMinimal) (hex : C.ExactPos) {j : ℕ} (_hj : 1 ≤ j)
    (hemp : IsEmpty (C.term j).Idx) :
    ∀ m, j ≤ m → IsEmpty (C.term m).Idx := by
  intro m hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction t with
  | zero => simpa using hemp
  | succ t ih =>
    have hd : C.d (j + t) = 0 := by
      refine Matrix.ext fun r c => ?_
      exact ((ih (by omega)).false r).elim
    exact minimal_exact_empty_of_d_zero C hmin hex (j + t) hd

/-- Any divisor of a nonzero homogeneous polynomial in `k[x₁, ..., xₙ]` is homogeneous. -/
lemma isHomogeneous_of_dvd_isHomogeneous {f q h : Poly k n} {D : ℕ}
    (hh_hom : h.IsHomogeneous D) (hh_ne : h ≠ 0) (hfq : f * q = h) :
    ∃ df dq : ℕ, f.IsHomogeneous df ∧ q.IsHomogeneous dq ∧ df + dq = D := by
  classical
  have hf_ne : f ≠ 0 := by rintro rfl; simp at hfq; exact hh_ne hfq.symm
  have hq_ne : q ≠ 0 := by rintro rfl; simp at hfq; exact hh_ne hfq.symm
  -- Degrees occurring in `f` and `q`
  let dfSet : Finset ℕ := f.support.image Finsupp.degree
  let dqSet : Finset ℕ := q.support.image Finsupp.degree
  have hdf_ne : dfSet.Nonempty := (MvPolynomial.support_nonempty.mpr hf_ne).image _
  have hdq_ne : dqSet.Nonempty := (MvPolynomial.support_nonempty.mpr hq_ne).image _
  set dmin := dfSet.min' hdf_ne
  set dmax := dfSet.max' hdf_ne
  set emin := dqSet.min' hdq_ne
  set emax := dqSet.max' hdq_ne
  have hdeg_add : ∀ a b : Fin n →₀ ℕ, (a + b).degree = a.degree + b.degree := fun a b => by
    change (a + b).sum (fun _ n => n) = a.sum (fun _ n => n) + b.sum (fun _ n => n)
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  -- Homogeneous components of `f` at `dmin` and `dmax` are nonzero
  have hcomp_ne : ∀ (p : Poly k n) (S : Finset ℕ) (hS : S = p.support.image Finsupp.degree)
      (t : ℕ), t ∈ S → MvPolynomial.homogeneousComponent t p ≠ 0 := by
    intro p S hS t ht
    rw [hS, Finset.mem_image] at ht
    obtain ⟨m, hm, rfl⟩ := ht
    intro h0
    have hc := congrArg (fun x : Poly k n => x.coeff m) h0
    rw [MvPolynomial.coeff_homogeneousComponent] at hc
    simp only [↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hc)
  have hf_min_ne : MvPolynomial.homogeneousComponent dmin f ≠ 0 :=
    hcomp_ne f dfSet rfl dmin (Finset.min'_mem _ _)
  have hf_max_ne : MvPolynomial.homogeneousComponent dmax f ≠ 0 :=
    hcomp_ne f dfSet rfl dmax (Finset.max'_mem _ _)
  have hq_min_ne : MvPolynomial.homogeneousComponent emin q ≠ 0 :=
    hcomp_ne q dqSet rfl emin (Finset.min'_mem _ _)
  have hq_max_ne : MvPolynomial.homogeneousComponent emax q ≠ 0 :=
    hcomp_ne q dqSet rfl emax (Finset.max'_mem _ _)
  -- In the integral domain `Poly k n`, `f_{dmin} * q_{emin} ≠ 0` and `f_{dmax} * q_{emax} ≠ 0`
  have hprod_min_eq : MvPolynomial.homogeneousComponent (dmin + emin) (f * q) =
      MvPolynomial.homogeneousComponent dmin f * MvPolynomial.homogeneousComponent emin q := by
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    by_cases hmt : m.degree = dmin + emin
    · simp only [hmt, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hx1 : x.1 ∈ f.support
      · by_cases hx2 : x.2 ∈ q.support
        · have h1 : dmin ≤ x.1.degree := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx1)
          have h2 : emin ≤ x.2.degree := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx2)
          have hsum : x.1.degree + x.2.degree = dmin + emin := by
            rw [← hmt, ← hx]; exact (hdeg_add x.1 x.2).symm
          have he1 : x.1.degree = dmin := by omega
          have he2 : x.2.degree = emin := by omega
          simp only [he1, he2, ↓reduceIte]
        · have h0 := MvPolynomial.notMem_support_iff.mp hx2
          split_ifs <;> simp [h0]
      · have h0 := MvPolynomial.notMem_support_iff.mp hx1
        split_ifs <;> simp [h0]
    · simp only [hmt, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h1 h2
      · exfalso; apply hmt
        rw [← hx, hdeg_add, h1, h2]
      · simp
      · simp
      · simp
  have hprod_max_eq : MvPolynomial.homogeneousComponent (dmax + emax) (f * q) =
      MvPolynomial.homogeneousComponent dmax f * MvPolynomial.homogeneousComponent emax q := by
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    by_cases hmt : m.degree = dmax + emax
    · simp only [hmt, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hx1 : x.1 ∈ f.support
      · by_cases hx2 : x.2 ∈ q.support
        · have h1 : x.1.degree ≤ dmax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx1)
          have h2 : x.2.degree ≤ emax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx2)
          have hsum : x.1.degree + x.2.degree = dmax + emax := by
            rw [← hmt, ← hx]; exact (hdeg_add x.1 x.2).symm
          have he1 : x.1.degree = dmax := by omega
          have he2 : x.2.degree = emax := by omega
          simp only [he1, he2, ↓reduceIte]
        · have h0 := MvPolynomial.notMem_support_iff.mp hx2
          split_ifs <;> simp [h0]
      · have h0 := MvPolynomial.notMem_support_iff.mp hx1
        split_ifs <;> simp [h0]
    · simp only [hmt, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h1 h2
      · exfalso; apply hmt
        rw [← hx, hdeg_add, h1, h2]
      · simp
      · simp
      · simp
  have hmin_eq_D : dmin + emin = D := by
    by_contra hne
    have h0 : MvPolynomial.homogeneousComponent (dmin + emin) h = 0 := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hm
      · exact hh_hom.coeff_eq_zero (by omega)
      · rfl
    rw [← hfq, hprod_min_eq] at h0
    exact mul_ne_zero hf_min_ne hq_min_ne h0
  have hmax_eq_D : dmax + emax = D := by
    by_contra hne
    have h0 : MvPolynomial.homogeneousComponent (dmax + emax) h = 0 := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hm
      · exact hh_hom.coeff_eq_zero (by omega)
      · rfl
    rw [← hfq, hprod_max_eq] at h0
    exact mul_ne_zero hf_max_ne hq_max_ne h0
  have hd_le : dmin ≤ dmax := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have he_le : emin ≤ emax := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hd_eq : dmin = dmax := by omega
  have he_eq : emin = emax := by omega
  refine ⟨dmin, emin, ?_, ?_, hmin_eq_D⟩
  · intro m hm
    have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
    have h1 : dmin ≤ m.degree := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    have h2 : m.degree ≤ dmax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmem)
    have hmd : m.degree = dmin := by omega
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    exact hmd
  · intro m hm
    have hmem : m ∈ q.support := MvPolynomial.mem_support_iff.mpr hm
    have h1 : emin ≤ m.degree := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    have h2 : m.degree ≤ emax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmem)
    have hmd : m.degree = emin := by omega
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    exact hmd

/-- In a UFD, a nonzero proper ideal whose generators have gcd `1` has height at least `2`. -/
lemma height_ge_two_of_no_common_irreducible {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsNoetherianRing R]
    {I' : Ideal R} (hI'_ne_bot : I' ≠ ⊥) (_hI'_ne_top : I' ≠ ⊤)
    (hcop : ∀ q : R, Irreducible q → ¬(∀ x ∈ I', q ∣ x)) :
    (2 : ℕ∞) ≤ I'.height := by
  by_contra hlt
  have hlt2 : I'.height < 2 := not_le.mp hlt
  have hne0 : I'.height ≠ 0 := by
    intro h0
    exact hI'_ne_bot (Ideal.height_eq_zero_iff_eq_bot.mp h0)
  have hheight1 : I'.height = 1 := by
    cases h : I'.height with
    | top => rw [h] at hlt2; exact (not_top_lt hlt2).elim
    | coe m =>
      rw [h] at hlt2 hne0
      have hm : m = 1 := by
        have hlt' : m < 2 := ENat.natCast_lt_natCast.mp hlt2
        have hne' : m ≠ 0 := fun hz => hne0 (by simp [hz])
        omega
      simp [hm]
  -- Pick a prime `P ≥ I'` of height `1`
  obtain ⟨P, hP_le, hP_prime, hP_ht⟩ : ∃ P : Ideal R, I' ≤ P ∧ P.IsPrime ∧ P.height = 1 := by
    have hex := Ideal.exists_isPrime_height_eq (I := I') (n := 1) (by simpa using hheight1)
    obtain ⟨P, hP_prime, hP_le, hP_ht⟩ := hex
    exact ⟨P, hP_le, hP_prime, by simpa using hP_ht⟩
  -- Pick a nonzero element `h ∈ I' ≤ P`, extract an irreducible factor `q ∈ P`
  have hex_h : ∃ h ∈ I', h ≠ 0 := by
    by_contra hall; push Not at hall
    apply hI'_ne_bot; rw [eq_bot_iff]; exact fun x hx => Ideal.mem_bot.mpr (hall x hx)
  obtain ⟨h, hh_mem, hh_ne⟩ := hex_h
  have hh_P : h ∈ P := hP_le hh_mem
  have hh_nunit : ¬IsUnit h := fun hu => hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hh_P hu)
  -- Factor `h` into irreducibles; since `P` is prime, some irreducible factor `q ∈ P`
  have hex_irr : ∃ q : R, Irreducible q ∧ q ∈ P := by
    obtain ⟨u, hu_irr, hu_ass⟩ : ∃ u : Multiset R,
        (∀ q ∈ u, Irreducible q) ∧ Associated u.prod h :=
      ⟨UniqueFactorizationMonoid.factors h,
        fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq,
        UniqueFactorizationMonoid.factors_prod hh_ne⟩
    obtain ⟨unit, hunit⟩ := hu_ass
    have hprod_P : u.prod ∈ P := by
      have : u.prod = h * (unit⁻¹ : Rˣ) := by
        rw [← hunit, mul_assoc, Units.mul_inv, mul_one]
      rw [this]; exact Ideal.mul_mem_right _ P hh_P
    clear hunit unit hh_P hh_mem hh_ne hh_nunit
    induction u using Multiset.induction_on with
    | empty =>
      simp only [Multiset.prod_zero] at hprod_P
      exact (hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hprod_P isUnit_one)).elim
    | cons a s ih =>
      rw [Multiset.prod_cons] at hprod_P
      rcases hP_prime.mem_or_mem hprod_P with ha | hs
      · exact ⟨a, hu_irr a (Multiset.mem_cons_self a s), ha⟩
      · exact ih (fun q hq => hu_irr q (Multiset.mem_cons_of_mem hq)) hs
  obtain ⟨q, hq_irr, hq_P⟩ := hex_irr
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hspan_prime : (Ideal.span {q}).IsPrime :=
    (Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime
  have hbot_lt : (⊥ : Ideal R) < Ideal.span {q} := by
    rw [lt_iff_le_and_ne]
    refine ⟨bot_le, ?_⟩
    intro heq
    have h0 : q ∈ (⊥ : Ideal R) := by rw [heq]; exact Ideal.subset_span rfl
    exact hq_prime.ne_zero (Ideal.mem_bot.mp h0)
  have hspan_le : Ideal.span {q} ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_P)
  -- Show `Ideal.span {q} = P` since `P.height = 1`
  have hspan_eq_P : Ideal.span {q} = P := by
    by_contra hne
    have hltP : Ideal.span {q} < P := lt_of_le_of_ne hspan_le hne
    have h1 : (⊥ : Ideal R).height + 1 ≤ (Ideal.span {q}).height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
    have h2 : (Ideal.span {q}).height + 1 ≤ P.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hltP
    rw [Ideal.height_bot] at h1
    rw [hP_ht] at h2
    have h2' : (2 : ℕ∞) ≤ (1 : ℕ∞) := by
      calc (2 : ℕ∞) = (0 + 1) + 1 := by rfl
        _ ≤ (Ideal.span {q}).height + 1 := add_le_add h1 (le_refl 1)
        _ ≤ 1 := h2
    exact absurd h2' (by decide)
  -- Therefore `I' ≤ Ideal.span {q}`, contradicting `hcop`!
  apply hcop q hq_irr
  intro x hx
  have hx' : x ∈ Ideal.span {q} := by rw [hspan_eq_P]; exact hP_le hx
  exact Ideal.mem_span_singleton.mp hx'

/-- **Corollary 3.3 (`weak`, third part — `p ≤ 5`):**
For any proper homogeneous ideal `I ⊂ S` (`I ≠ ⊤`) with minimal graded free resolution
`G : IdealFreeRes k n I` of length `p ≤ 5`, assuming the classical linear-section existence for
proper homogeneous ideals of height `≥ 2`, weak convexity
`T_p(S / I) ≤ T_i(S / I) + T_{p - i}(S / I)` holds for ALL splits `0 ≤ i ≤ p`. -/
theorem corollary_weak_le_five {I : Ideal (Poly k n)} (hI_ne_top : I ≠ ⊤)
    (G : IdealFreeRes k n I) (hG_min : G.IsMinimal)
    {p : ℕ} (hG_len : G.HasLength p) (hp : p ≤ 5)
    (hsec_all : ∀ (J : Ideal (Poly k n)), J ≠ ⊤ →
      ∀ q : ℕ, 1 ≤ q → (q : ℕ∞) ≤ J.height → HasLinearSection k n J q) :
    ∀ i, i ≤ p → G.maxShiftAt p ≤ G.maxShiftAt i + G.maxShiftAt (p - i) := by
  classical
  intro i hi
  -- Endpoints `i = 0` or `i = p` hold with equality!
  by_cases hi0 : i = 0
  · subst hi0
    have hG0 : G.maxShiftAt 0 = (0 : WithBot ℤ) := by
      unfold GradedFreeComplex.maxShiftAt; rw [G.term_zero]; exact GradedFreeMod.maxShift_single 0
    rw [hG0, Nat.sub_zero, zero_add]
  by_cases hip : i = p
  · subst hip
    have hG0 : G.maxShiftAt 0 = (0 : WithBot ℤ) := by
      unfold GradedFreeComplex.maxShiftAt; rw [G.term_zero]; exact GradedFreeMod.maxShift_single 0
    rw [Nat.sub_self, hG0, add_zero]
  -- Now `1 ≤ i` and `1 ≤ p - i`, so `p ≥ 2`!
  have hi_pos : 1 ≤ i := by omega
  have hpi_pos : 1 ≤ p - i := by omega
  -- If `I = ⊥`, minimal Nakayama gives `p = 0`, contradicting `1 ≤ i ≤ p - 1`!
  by_cases hI_bot : I = ⊥
  · exfalso
    have hd0 : G.d 0 = 0 := by
      refine Matrix.ext fun r c => ?_
      set uG : (G.term 0).Idx := cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()
      have hsubG : Subsingleton (G.term 0).Idx := by
        rw [G.term_zero]; change Subsingleton Unit; infer_instance
      rw [hsubG.elim r uG]
      have hmem : G.d 0 uG c ∈ I := by
        rw [G.image_d0]
        refine ⟨Pi.single c 1, ?_⟩
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, uG]
      have h0 : G.d 0 uG c ∈ (⊥ : Ideal (Poly k n)) := hI_bot ▸ hmem
      exact Ideal.mem_bot.mp h0
    have hemp1 : IsEmpty (G.term 1).Idx :=
      minimal_exact_empty_of_d_zero G.toGradedFreeComplex hG_min G.exact_pos 0 hd0
    have hempp : IsEmpty (G.term p).Idx :=
      minimal_exact_empty_ge G.toGradedFreeComplex hG_min G.exact_pos (le_refl 1) hemp1 p (by omega)
    have hcard0 : (G.term p).rank = 0 := Fintype.card_eq_zero_iff.mpr hempp
    have := hG_len.1; omega
  -- If `I.height ≥ 2`, apply `corollary_weak_le_two_c_add_one` with `c = 2` (`p ≤ 5 = 2 * 2 + 1`)!
  by_cases hht2 : (2 : ℕ∞) ≤ I.height
  · exact corollary_weak_le_two_c_add_one G hG_min hG_len (c := 2) (by omega)
      (fun q hq1 hq2 => hsec_all I hI_ne_top q hq1 (le_trans (ENat.natCast_le_natCast.mpr hq2) hht2))
      i hi
  -- Otherwise `I ≠ ⊥`, extract the homogeneous gcd `f` of the generators `g a = G.d 0 uG a`!
  set uG : (G.term 0).Idx := cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()
  have hsubG : Subsingleton (G.term 0).Idx := by
    rw [G.term_zero]; change Subsingleton Unit; infer_instance
  let g : (G.term 1).Idx → Poly k n := fun a => G.d 0 uG a
  have hG0_shift : ∀ u : (G.term 0).Idx, (G.term 0).shift u = 0 := by
    have h0 := G.term_zero
    intro u; revert u; rw [h0]; intro _; rfl
  -- `g` is not identically zero (otherwise `I = ⊥`)
  have hex_g : ∃ a₀ : (G.term 1).Idx, g a₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hI_bot
    rw [eq_bot_iff]
    intro x hx
    rw [G.image_d0] at hx
    obtain ⟨v, hv⟩ := hx
    rw [Ideal.mem_bot, ← hv]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun a _ => by rw [show G.d 0 uG a = 0 from hall a, zero_mul]
  obtain ⟨a₀, ha₀_ne⟩ := hex_g
  -- Extract a greatest common divisor `f` of `g : (G.term 1).Idx → Poly k n` using `GCDMonoid`
  have hex_gcd : ∃ f : Poly k n,
      (∀ a : (G.term 1).Idx, f ∣ g a) ∧ (∀ d : Poly k n, (∀ a, d ∣ g a) → d ∣ f) := by
    let : GCDMonoid (Poly k n) := UniqueFactorizationMonoid.toGCDMonoid (Poly k n)
    have hfin : ∀ S : Finset (G.term 1).Idx,
        ∃ f : Poly k n, (∀ a ∈ S, f ∣ g a) ∧ (∀ d : Poly k n, (∀ a ∈ S, d ∣ g a) → d ∣ f) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim, fun d _ => dvd_zero d⟩
      | insert b s _ ih =>
        obtain ⟨f₀, hf₀_dvd, hf₀_max⟩ := ih
        refine ⟨GCDMonoid.gcd (g b) f₀, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | has
          · exact GCDMonoid.gcd_dvd_left _ _
          · exact dvd_trans (GCDMonoid.gcd_dvd_right _ _) (hf₀_dvd a has)
        · intro d hd
          exact GCDMonoid.dvd_gcd (hd b (Finset.mem_insert_self _ _))
            (hf₀_max d fun a has => hd a (Finset.mem_insert_of_mem has))
    obtain ⟨f, hf1, hf2⟩ := hfin Finset.univ
    exact ⟨f, fun a => hf1 a (Finset.mem_univ a), fun d hd => hf2 d fun a _ => hd a⟩
  obtain ⟨f, hf_dvd, hf_max⟩ := hex_gcd
  have hf_ne : f ≠ 0 := by
    intro h0
    have := hf_dvd a₀
    rw [h0, zero_dvd_iff] at this
    exact ha₀_ne this
  -- Each `g a` is homogeneous of degree `(G.term 1).shift a` (when `g a ≠ 0`), so `f` is homogeneous!
  have ha₀_hom_int : PolyHomogInt (g a₀) ((G.term 1).shift a₀) := by
    have h := G.d_homog 0 uG a₀
    rw [hG0_shift uG, sub_zero, add_zero] at h
    exact h
  have ha₀_deg_nn : 0 ≤ (G.term 1).shift a₀ := polyHomogInt_nonneg_of_ne_zero ha₀_hom_int ha₀_ne
  have ha₀_hom : (g a₀).IsHomogeneous ((G.term 1).shift a₀).toNat := by
    unfold PolyHomogInt at ha₀_hom_int
    simpa only [ha₀_deg_nn, ↓reduceIte] using ha₀_hom_int
  obtain ⟨q₀, hq₀⟩ := hf_dvd a₀
  obtain ⟨df, _, hf_hom, _, _⟩ := isHomogeneous_of_dvd_isHomogeneous ha₀_hom ha₀_ne hq₀.symm
  -- Divide each `g a` by `f` to get `g' a` with `f * g' a = g a`
  choose g' hg' using hf_dvd
  -- `g' a` satisfies `PolyHomogInt (g' a) ((G.term 1).shift a - df)`!
  have hg'_hom : ∀ a : (G.term 1).Idx, PolyHomogInt (g' a) ((G.term 1).shift a - (df : ℤ)) := by
    intro a
    by_cases hga : g a = 0
    · have h0 : g' a = 0 := by
        have hmul : f * g' a = 0 := (hg' a).symm.trans hga
        exact (mul_eq_zero.mp hmul).resolve_left hf_ne
      rw [h0]; exact polyHomogInt_zero _
    · have hga_int : PolyHomogInt (g a) ((G.term 1).shift a) := by
        have h := G.d_homog 0 uG a
        rw [hG0_shift uG, sub_zero, add_zero] at h
        exact h
      have hnn := polyHomogInt_nonneg_of_ne_zero hga_int hga
      have hga_hom : (g a).IsHomogeneous ((G.term 1).shift a).toNat := by
        unfold PolyHomogInt at hga_int; simpa only [hnn, ↓reduceIte] using hga_int
      obtain ⟨df', dg', hf_hom', hg'_h, hsum⟩ := isHomogeneous_of_dvd_isHomogeneous hga_hom hga (hg' a).symm
      have hdf_eq : df' = df := hf_hom'.inj_right hf_hom hf_ne
      subst hdf_eq
      have hsub_nn : 0 ≤ (G.term 1).shift a - (df' : ℤ) := by omega
      have hto : ((G.term 1).shift a - (df' : ℤ)).toNat = dg' := by omega
      unfold PolyHomogInt
      simp only [hsub_nn, ↓reduceIte, hto]
      exact hg'_h
  -- Define `I' := Ideal.span (Set.range g')`
  let I' : Ideal (Poly k n) := Ideal.span (Set.range g')
  have hI'_ne_bot : I' ≠ ⊥ := by
    intro h0
    have hmem : g' a₀ ∈ (⊥ : Ideal (Poly k n)) := by
      rw [← h0]; exact Ideal.subset_span ⟨a₀, rfl⟩
    have hg'0 : g' a₀ = 0 := Ideal.mem_bot.mp hmem
    have := hg' a₀; rw [hg'0, mul_zero] at this
    exact ha₀_ne this
  -- Case 1: `I' = ⊤` (principal ideal `I = (f)`): prove `p ≤ 1`, contradicting `p ≥ 2`!
  by_cases hI'_top : I' = ⊤
  · exfalso
    have h1_mem : (1 : Poly k n) ∈ I' := by rw [hI'_top]; trivial
    have hex_unit : ∃ a₁ : (G.term 1).Idx, MvPolynomial.constantCoeff (g' a₁) ≠ 0 := by
      by_contra hall; push Not at hall
      have hle_m : I' ≤ homMaxIdeal k n := by
        rw [Ideal.span_le]
        rintro _ ⟨a, rfl⟩
        exact hall a
      have h1m : MvPolynomial.constantCoeff (1 : Poly k n) = 0 := hle_m h1_mem
      rw [map_one] at h1m
      exact one_ne_zero h1m
    obtain ⟨a₁, ha₁_cc⟩ := hex_unit
    have ha₁_ne : g' a₁ ≠ 0 := fun h0 => ha₁_cc (by rw [h0, map_zero])
    have ha₁_deg0 : (G.term 1).shift a₁ - (df : ℤ) = 0 := by
      have hhom := hg'_hom a₁
      have hnn := polyHomogInt_nonneg_of_ne_zero hhom ha₁_ne
      unfold PolyHomogInt at hhom; simp only [hnn, ↓reduceIte] at hhom
      by_contra hne0
      have hpos : 0 < ((G.term 1).shift a₁ - (df : ℤ)).toNat := by omega
      exact ha₁_cc (constantCoeff_eq_zero_of_isHomogeneous_pos hhom hpos)
    have ha₁_C : g' a₁ = MvPolynomial.C (MvPolynomial.constantCoeff (g' a₁)) := by
      have hhom := hg'_hom a₁
      rw [ha₁_deg0] at hhom
      unfold PolyHomogInt at hhom; simp only [le_refl, ↓reduceIte] at hhom
      ext m
      by_cases hm : m = 0
      · subst hm; simp [MvPolynomial.constantCoeff_eq]
      · have hdeg : m.degree ≠ 0 := by
          intro hd; apply hm; ext t
          have hle : m t ≤ m.degree := by
            by_cases h0 : m t = 0
            · rw [h0]; exact Nat.zero_le _
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
          simp only [FunLike.coe_zero, Pi.zero_apply]
          omega
        rw [hhom.coeff_eq_zero hdeg, MvPolynomial.coeff_C]
        simp [hm]
    have huniq : ∀ a : (G.term 1).Idx, a = a₁ := by
      intro a
      by_contra hne
      let uinv : Poly k n := MvPolynomial.C (MvPolynomial.constantCoeff (g' a₁))⁻¹
      let v : (G.term 1).Idx → Poly k n := Pi.single a 1 - Pi.single a₁ (uinv * g' a)
      have hv_cyc : (G.d 0).mulVec v = 0 := by
        funext r
        rw [hsubG.elim r uG]
        simp only [Matrix.mulVec, dotProduct, v, Pi.sub_apply, Pi.single_apply, mul_sub,
          Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Pi.zero_apply]
        change g a - g a₁ * (uinv * g' a) = 0
        rw [hg' a, hg' a₁, ha₁_C]
        have hcc : MvPolynomial.C (MvPolynomial.constantCoeff (g' a₁)) * uinv = 1 := by
          dsimp [uinv]; rw [← map_mul, mul_inv_cancel₀ ha₁_cc, map_one]
        calc f * g' a - f * MvPolynomial.C (MvPolynomial.constantCoeff (g' a₁)) * (uinv * g' a)
            = f * g' a - f * (MvPolynomial.C (MvPolynomial.constantCoeff (g' a₁)) * uinv) * g' a := by ring
          _ = 0 := by rw [hcc]; ring
      obtain ⟨w, hw⟩ := G.exact_pos 0 v hv_cyc
      have ha_eq := congrFun hw a
      simp only [v, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero,
        Matrix.mulVec, dotProduct] at ha_eq
      have hcc := congrArg MvPolynomial.constantCoeff ha_eq
      rw [map_sum, map_one] at hcc
      have h0 : ∑ x, MvPolynomial.constantCoeff (G.d 1 a x * w x) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [map_mul, hG_min 1 a x, zero_mul]
      rw [h0] at hcc
      exact zero_ne_one hcc
    have hga₁_ne : g a₁ ≠ 0 := by
      rw [hg' a₁]; exact mul_ne_zero hf_ne ha₁_ne
    have hd1 : G.d 1 = 0 := by
      refine Matrix.ext fun a c => ?_
      have ha : a = a₁ := huniq a
      subst a
      have hsq : (G.d 0 * G.d 1) uG c = 0 := by rw [G.d_sq 0]; rfl
      rw [Matrix.mul_apply] at hsq
      have huniv : (Finset.univ : Finset (G.term 1).Idx) = {a₁} := by
        ext x; simp [huniq x]
      rw [huniv, Finset.sum_singleton] at hsq
      exact (mul_eq_zero.mp hsq).resolve_left hga₁_ne
    have hemp2 : IsEmpty (G.term 2).Idx :=
      minimal_exact_empty_of_d_zero G.toGradedFreeComplex hG_min G.exact_pos 1 hd1
    have hempp : IsEmpty (G.term p).Idx :=
      minimal_exact_empty_ge G.toGradedFreeComplex hG_min G.exact_pos (by omega : 1 ≤ 2) hemp2 p (by omega)
    have hcard0 : (G.term p).rank = 0 := Fintype.card_eq_zero_iff.mpr hempp
    have := hG_len.1; omega
  -- Case 2: `I' ≠ ⊤`! Prove `2 ≤ I'.height` using `height_ge_two_of_no_common_irreducible`!
  have hI'_ht2 : (2 : ℕ∞) ≤ I'.height := by
    apply height_ge_two_of_no_common_irreducible hI'_ne_bot hI'_top
    intro q hq_irr hq_all
    have hfq_dvd : ∀ a : (G.term 1).Idx, f * q ∣ g a := by
      intro a
      obtain ⟨t, ht⟩ := hq_all (g' a) (Ideal.subset_span ⟨a, rfl⟩)
      exact ⟨t, by rw [hg' a, ht]; ring⟩
    have hdvd_f : f * q ∣ f := hf_max (f * q) hfq_dvd
    obtain ⟨t, ht⟩ := hdvd_f
    have hqt : q * t = 1 := mul_left_cancel₀ hf_ne (by calc f * (q * t) = f * q * t := by ring
      _ = f := ht.symm
      _ = f * 1 := (mul_one f).symm)
    exact hq_irr.not_isUnit (isUnit_of_dvd_one ⟨t, hqt.symm⟩)
  -- Build the shifted minimal resolution `G' : IdealFreeRes k n I'` of length `p`!
  let G' : IdealFreeRes k n I' :=
    { term := fun j => match j with
        | 0 => G.term 0
        | j' + 1 => (G.term (j' + 1)).shiftBy (-(df : ℤ))
      d := fun j => match j with
        | 0 => Matrix.of fun _ a => g' a
        | j' + 1 => G.d (j' + 1)
      d_homog := fun j => by
        cases j with
        | zero =>
          intro r a
          have hr : r = uG := hsubG.elim r uG
          subst hr
          change PolyHomogInt (g' a) ((G.term 1).shift a + -(df : ℤ) - (G.term 0).shift uG + 0)
          rw [hG0_shift uG]
          have heq : (G.term 1).shift a + -(df : ℤ) - 0 + 0 = (G.term 1).shift a - (df : ℤ) := by ring
          rw [heq]
          exact hg'_hom a
        | succ j' =>
          intro r a
          change PolyHomogInt (G.d (j' + 1) r a)
            (((G.term (j' + 2)).shift a + -(df : ℤ)) - ((G.term (j' + 1)).shift r + -(df : ℤ)) + 0)
          have heq : ((G.term (j' + 2)).shift a + -(df : ℤ)) -
              ((G.term (j' + 1)).shift r + -(df : ℤ)) + 0 =
              (G.term (j' + 2)).shift a - (G.term (j' + 1)).shift r + 0 := by ring
          rw [heq]
          exact G.d_homog (j' + 1) r a
      d_sq := fun j => by
        cases j with
        | zero =>
          refine Matrix.ext fun r c => ?_
          have hr : r = uG := hsubG.elim r uG
          subst hr
          rw [Matrix.mul_apply]
          simp only [Matrix.of_apply, Matrix.zero_apply]
          apply mul_left_cancel₀ hf_ne
          rw [mul_zero, Finset.mul_sum]
          let c' : (G.term 2).Idx := c
          have hsq : (G.d 0 * G.d 1) uG c' = 0 := by rw [G.d_sq 0]; rfl
          rw [Matrix.mul_apply] at hsq
          rw [← hsq]
          apply Finset.sum_congr rfl
          intro a _
          rw [← mul_assoc, ← show G.d 0 uG a = f * g' a from hg' a]
        | succ j' => exact G.d_sq (j' + 1)
      term_zero := G.term_zero
      exact_pos := fun j v hv => by
        cases j with
        | zero =>
          have hvG : (G.d 0).mulVec v = 0 := by
            funext r
            have hr : r = uG := hsubG.elim r uG
            subst hr
            have hv0 : ∑ a : (G.term 1).Idx, g' a * v a = 0 := by
              have h0 := congrFun hv uG
              change ∑ a : (G.term 1).Idx, g' a * v a = 0 at h0
              exact h0
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
            calc ∑ a : (G.term 1).Idx, G.d 0 uG a * v a = ∑ a, f * (g' a * v a) :=
                  Finset.sum_congr rfl fun a _ => by
                    rw [show G.d 0 uG a = f * g' a from hg' a]; ring
              _ = f * ∑ a, g' a * v a := (Finset.mul_sum _ _ _).symm
              _ = 0 := by rw [hv0, mul_zero]
          exact G.exact_pos 0 v hvG
        | succ j' => exact G.exact_pos (j' + 1) v hv
      image_d0 := fun x => by
        constructor
        · intro hx
          refine Submodule.span_induction
            (p := fun y _ => ∃ v : (G.term 1).Idx → Poly k n,
              (Matrix.of fun (_ : (G.term 0).Idx) (a : (G.term 1).Idx) => g' a).mulVec v uG = y)
            ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨a, rfl⟩
            exact ⟨Pi.single a 1, by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
          · exact ⟨0, by simp⟩
          · rintro _ _ _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
            exact ⟨v₁ + v₂, by simp [Matrix.mulVec_add]⟩
          · rintro c _ _ ⟨v, rfl⟩
            exact ⟨c • v, by simp [Matrix.mulVec_smul]⟩
        · rintro ⟨v, rfl⟩
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
          exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, rfl⟩) }
  -- `G'` is minimal (since `g' a` is homogeneous and in proper ideal `I'`, so `constantCoeff (g' a) = 0`!)
  have hG'_min : G'.IsMinimal := by
    intro j r a
    cases j with
    | zero =>
      change MvPolynomial.constantCoeff (g' a) = 0
      by_contra hcc
      have ha_ne : g' a ≠ 0 := fun h0 => hcc (by rw [h0, map_zero])
      have hhom := hg'_hom a
      have hnn := polyHomogInt_nonneg_of_ne_zero hhom ha_ne
      unfold PolyHomogInt at hhom; simp only [hnn, ↓reduceIte] at hhom
      have hdeg0 : ((G.term 1).shift a - (df : ℤ)).toNat = 0 := by
        by_contra hne0
        exact hcc (constantCoeff_eq_zero_of_isHomogeneous_pos hhom (Nat.pos_of_ne_zero hne0))
      rw [hdeg0] at hhom
      have hC : g' a = MvPolynomial.C (MvPolynomial.constantCoeff (g' a)) := by
        ext m
        by_cases hm : m = 0
        · subst hm; simp [MvPolynomial.constantCoeff_eq]
        · have hdeg : m.degree ≠ 0 := by
            intro hd; apply hm; ext t
            have hle : m t ≤ m.degree := by
              by_cases h0 : m t = 0
              · rw [h0]; exact Nat.zero_le _
              · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
            simp only [FunLike.coe_zero, Pi.zero_apply]
            omega
          rw [hhom.coeff_eq_zero hdeg, MvPolynomial.coeff_C]
          simp [hm]
      have hunit : IsUnit (g' a) := by
        rw [hC]; exact (IsUnit.mk0 _ hcc).map MvPolynomial.C
      exact hI'_top (Ideal.eq_top_of_isUnit_mem I' (Ideal.subset_span ⟨a, rfl⟩) hunit)
    | succ j' => exact hG_min (j' + 1) r a
  -- `G'` has the same length `p`
  have hG'_len : G'.HasLength p := by
    have hp_pos : 0 < p := by omega
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
    exact ⟨hG_len.1, fun m hm => by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact hG_len.2 (m' + 1) hm⟩
  -- Apply `corollary_weak_le_two_c_add_one` to `G'` with `c = 2`!
  have hG'_weak := corollary_weak_le_two_c_add_one G' hG'_min hG'_len (c := 2) (by omega)
    (fun q hq1 hq2 => hsec_all I' hI'_top q hq1 (le_trans (ENat.natCast_le_natCast.mpr hq2) hI'_ht2))
    i hi
  -- Relate `G.maxShiftAt j` and `G'.maxShiftAt j` for every `j ≥ 1`:
  -- `G.maxShiftAt j = G'.maxShiftAt j + df`!
  have hshift_pos : ∀ j : ℕ, 1 ≤ j →
      G.maxShiftAt j = G'.maxShiftAt j + ((df : ℤ) : WithBot ℤ) := by
    intro j hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    change (G.term (j' + 1)).maxShift =
      ((G.term (j' + 1)).shiftBy (-(df : ℤ))).maxShift + ((df : ℤ) : WithBot ℤ)
    unfold GradedFreeMod.maxShift GradedFreeMod.shiftBy
    by_cases hne : (Finset.univ : Finset (G.term (j' + 1)).Idx).Nonempty
    · obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun a => ((G.term (j' + 1)).shift a : WithBot ℤ))
      obtain ⟨a₂, _, ha₂⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun a => (((G.term (j' + 1)).shift a + -(df : ℤ) : ℤ) : WithBot ℤ))
      rw [ha₁, ha₂, ← WithBot.coe_add]
      apply le_antisymm
      · have hle : (((G.term (j' + 1)).shift a₁ + -(df : ℤ) : ℤ) : WithBot ℤ) ≤
            (((G.term (j' + 1)).shift a₂ + -(df : ℤ) : ℤ) : WithBot ℤ) := by
          rw [← ha₂]
          exact Finset.le_sup (f := fun a => (((G.term (j' + 1)).shift a + -(df : ℤ) : ℤ) : WithBot ℤ))
            (Finset.mem_univ a₁)
        have hle' := WithBot.coe_le_coe.mp hle
        exact WithBot.coe_le_coe.mpr (by omega)
      · have hle : (((G.term (j' + 1)).shift a₂ : ℤ) : WithBot ℤ) ≤
            (((G.term (j' + 1)).shift a₁ : ℤ) : WithBot ℤ) := by
          rw [← ha₁]
          exact Finset.le_sup (f := fun a => ((G.term (j' + 1)).shift a : WithBot ℤ))
            (Finset.mem_univ a₂)
        have hle' := WithBot.coe_le_coe.mp hle
        exact WithBot.coe_le_coe.mpr (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sup_empty, Finset.sup_empty]
      simp
  rw [hshift_pos p (by omega), hshift_pos i hi_pos, hshift_pos (p - i) hpi_pos]
  have hdf_nn : (0 : WithBot ℤ) ≤ ((df : ℤ) : WithBot ℤ) :=
    WithBot.coe_le_coe.mpr (Int.natCast_nonneg df)
  calc G'.maxShiftAt p + ((df : ℤ) : WithBot ℤ)
      ≤ (G'.maxShiftAt i + G'.maxShiftAt (p - i)) + ((df : ℤ) : WithBot ℤ) :=
        add_le_add hG'_weak (le_refl _)
    _ = (G'.maxShiftAt i + ((df : ℤ) : WithBot ℤ)) + (G'.maxShiftAt (p - i) + (0 : WithBot ℤ)) := by
        rw [add_zero]; ac_rfl
    _ ≤ (G'.maxShiftAt i + ((df : ℤ) : WithBot ℤ)) + (G'.maxShiftAt (p - i) + ((df : ℤ) : WithBot ℤ)) :=
        add_le_add (le_refl _) (add_le_add (le_refl _) hdf_nn)

end Corollary5

end McCulloughShift
