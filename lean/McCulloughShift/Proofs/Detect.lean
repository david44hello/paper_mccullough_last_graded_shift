-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import McCulloughShift.Proofs.KoszulDual
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Lemma 2.1 (`detect`): Nonvanishing on a Linear Section via Dual Koszul Homotopy

This file proves Lemma 2.1 (`detect`) using the self-contained descending
dual-Koszul homotopy argument from Section 2 (lines 129–150), with zero external axioms:
1. Base change along any field extension `ι : k →+* K` preserves exactness of complexes of
   finite free `Poly k n`-modules (proved directly via a `k`-basis of `K`).
2. Lifting the Koszul complex `K_{S_K}(yLift)` to `G_K` for lifts `yLift_j ∈ J_K` of `y_j ∈ J_K R`.
3. Composing with `η ⊗_S R` to obtain a chain map `a : K_R(y) → R ⊗_S P` nonzero mod `𝔪_R` at `0`.
4. Descending dual-Koszul homotopy from `j = q` down to `j = 0`: if `η_q ⊗_S R/(y) = 0`, then
   `a` is null-homotopic, contradicting minimality of `P` and `a₀(1) ∉ 𝔪_R (R ⊗_S P₀)`.
-/

@[expose] public section
noncomputable section

namespace McCulloughShift

section BaseChangeExactness

variable {k K : Type*} [Field k] [Field K] {n : ℕ}

/-- Coordinate extraction of a polynomial `p : Poly K n` along a `k`-basis element `j` of `K`. -/
def polyCoord {ι_b : Type*} [Algebra k K] (b : Module.Basis ι_b k K) (j : ι_b)
    (p : Poly K n) : Poly k n :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (p.coeff m) j)

lemma coeff_polyCoord {ι_b : Type*} [Algebra k K] (b : Module.Basis ι_b k K) (j : ι_b)
    (p : Poly K n) (m : Fin n →₀ ℕ) :
    (polyCoord b j p).coeff m = b.repr (p.coeff m) j := by
  classical
  unfold polyCoord
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro x _ hxm; simp [hxm.symm]
    · intro h; exact (h hm).elim
  · have h0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [h0, map_zero, zero_apply]
    apply Finset.sum_eq_zero
    intro x hx
    have hxm : x ≠ m := fun h => hm (h ▸ hx)
    simp [hxm.symm]

lemma polyCoord_zero {ι_b : Type*} [Algebra k K] (b : Module.Basis ι_b k K) (j : ι_b) :
    polyCoord b j (0 : Poly K n) = 0 := by
  ext m; simp [coeff_polyCoord]

lemma polyCoord_add {ι_b : Type*} [Algebra k K] (b : Module.Basis ι_b k K) (j : ι_b)
    (p q : Poly K n) :
    polyCoord b j (p + q) = polyCoord b j p + polyCoord b j q := by
  ext m; simp [coeff_polyCoord]

lemma polyCoord_sum {ι_b α : Type*} [Algebra k K] (b : Module.Basis ι_b k K) (j : ι_b)
    (s : Finset α) (f : α → Poly K n) :
    polyCoord b j (∑ a ∈ s, f a) = ∑ a ∈ s, polyCoord b j (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyCoord_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, polyCoord_add, ih]

private lemma finsupp_sum_eval {ι_b α : Type*} {R : Type*} [AddCommMonoid R]
    (s : Finset α) (f : α → ι_b →₀ R) (j : ι_b) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma polyCoord_map_mul {ι_b : Type*} [Algebra k K] (b : Module.Basis ι_b k K) (j : ι_b)
    (f : Poly k n) (p : Poly K n) :
    polyCoord b j (MvPolynomial.map (algebraMap k K) f * p) = f * polyCoord b j p := by
  ext m
  rw [coeff_polyCoord, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum, finsupp_sum_eval]
  apply Finset.sum_congr rfl
  intro x _
  rw [MvPolynomial.coeff_map, ← Algebra.smul_def, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    coeff_polyCoord]

/-- Finite set of basis indices supporting all coefficients of a polynomial `p : Poly K n`. -/
def polyBasisSupport {ι_b : Type*} [DecidableEq ι_b] [Algebra k K]
    (b : Module.Basis ι_b k K) (p : Poly K n) : Finset ι_b :=
  p.support.biUnion fun m => (b.repr (p.coeff m)).support

lemma poly_eq_sum_polyCoord {ι_b : Type*} [DecidableEq ι_b] [Algebra k K]
    (b : Module.Basis ι_b k K) (p : Poly K n) {S : Finset ι_b}
    (hS : polyBasisSupport b p ⊆ S) :
    p = ∑ j ∈ S, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k K) (polyCoord b j p) := by
  ext m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ j ∈ S,
      (MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k K) (polyCoord b j p)).coeff m =
      (b.repr (p.coeff m) j) • b j := by
    intro j _
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, coeff_polyCoord, Algebra.smul_def, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  have hsub : (b.repr (p.coeff m)).support ⊆ S := by
    by_cases hm : m ∈ p.support
    · exact Finset.Subset.trans
        (Finset.subset_biUnion_of_mem (fun m' => (b.repr (p.coeff m')).support) hm) hS
    · have h0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [h0]
  have hsum : ∑ x ∈ S, (b.repr (p.coeff m) x) • b x =
      (b.repr (p.coeff m)).sum (fun x c => c • b x) :=
    (Finsupp.sum_of_support_subset _ hsub (fun x c => c • b x) (by intro _ _; simp)).symm
  rw [hsum]
  exact (b.linearCombination_repr (p.coeff m)).symm

/-- Base change along a field extension `ι : k →+* K` preserves exactness of finite free
complexes over `Poly k n`. -/
theorem baseChange_exactPos (ι : k →+* K) (C : GradedFreeComplex k n) (hC : C.ExactPos) :
    ∀ (i : ℕ) (v : (C.term (i + 1)).Idx → Poly K n),
      ((C.d i).map (MvPolynomial.map ι)).mulVec v = 0 →
        ∃ w : (C.term (i + 2)).Idx → Poly K n,
          ((C.d (i + 1)).map (MvPolynomial.map ι)).mulVec w = v := by
  classical
  let _ : Algebra k K := ι.toAlgebra
  have hι : ι = algebraMap k K := rfl
  rw [hι]
  let b := Module.Basis.ofVectorSpace k K
  intro i v hv
  let S : Finset (Module.Basis.ofVectorSpaceIndex k K) :=
    Finset.univ.biUnion fun a => polyBasisSupport b (v a)
  have hcoord_cyc : ∀ j, (C.d i).mulVec (fun a => polyCoord b j (v a)) = 0 := by
    intro j
    funext r
    have hr := congrFun hv r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hr ⊢
    have hpc := congrArg (polyCoord b j) hr
    rw [polyCoord_sum, polyCoord_zero] at hpc
    simpa [polyCoord_map_mul] using hpc
  choose w hw using fun j => hC i (fun a => polyCoord b j (v a)) (hcoord_cyc j)
  refine ⟨fun c => ∑ j ∈ S, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k K) (w j c), ?_⟩
  funext a
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  trans ∑ j ∈ S, MvPolynomial.C (b j) *
      MvPolynomial.map (algebraMap k K) (((C.d (i + 1)).mulVec (w j)) a)
  · simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro c _
    ring
  · simp only [hw]
    exact (poly_eq_sum_polyCoord b (v a)
      (Finset.subset_biUnion_of_mem (fun x => polyBasisSupport b (v x)) (Finset.mem_univ a))).symm

/-- Base change along `ι : k →+* K` maps `J.map (MvPolynomial.map ι)` into `im(d₀)` of `G_K`. -/
lemma baseChange_imD0_subset (ι : k →+* K) {J : Ideal (Poly k n)} (G : IdealFreeRes k n J) :
    ∀ p ∈ J.map (MvPolynomial.map ι),
      ∃ v : (G.term 1).Idx → Poly K n,
        ((G.d 0).map (MvPolynomial.map ι)).mulVec v
          (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()) = p := by
  intro p hp
  rw [Ideal.map] at hp
  refine Submodule.span_induction
    (p := fun q _ => ∃ v : (G.term 1).Idx → Poly K n,
      ((G.d 0).map (MvPolynomial.map ι)).mulVec v
        (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()) = q)
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨v, hv⟩ := (G.image_d0 f).mp hf
    refine ⟨fun c => MvPolynomial.map ι (v c), ?_⟩
    rw [← hv]
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  · exact ⟨0, by simp⟩
  · rintro _ _ _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    exact ⟨v₁ + v₂, by simp [Matrix.mulVec_add]⟩
  · rintro a _ _ ⟨v, rfl⟩
    exact ⟨a • v, by simp [Matrix.mulVec_smul]⟩

end BaseChangeExactness

private lemma mul_eq_zero_of_rows_vecMul {R : Type*} [CommRing R] {I J L : Type}
    [Fintype I] [Fintype J] [Fintype L]
    (A : Matrix I J R) (B : Matrix J L R) :
    A * B = 0 ↔ ∀ r : I, Matrix.vecMul (fun c => A r c) B = 0 := by
  constructor
  · intro h r
    funext c
    simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct] using congrFun (congrFun h r) c
  · intro h
    apply Matrix.ext; intro r c
    simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct] using congrFun (h r) c

/-- Lift the Koszul complex `K_{S_K}(yLift)` to `G_K` for elements `yLift : Fin q → J_K`. -/
private lemma liftKoszulToRes {k : Type*} [Field k] {n q : ℕ} {J : Ideal (Poly k n)}
    (G : IdealFreeRes k n J) (K : Type*) [Field K] (ι : k →+* K)
    (yLift : Fin q → Poly K n) (hyLift : ∀ j, yLift j ∈ J.map (MvPolynomial.map ι)) :
    ∃ φ : ∀ i, Matrix (G.term i).Idx (koszulIdx q i) (Poly K n),
      φ 0 (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()) () = 1 ∧
      ∀ i, ((G.d i).map (MvPolynomial.map ι)) * φ (i + 1) = φ i * koszulD yLift i := by
  classical
  set uG : (G.term 0).Idx := cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()
  have hsubG : Subsingleton (G.term 0).Idx := by
    rw [G.term_zero]; change Subsingleton Unit; infer_instance
  let φ0 : Matrix (G.term 0).Idx (koszulIdx q 0) (Poly K n) := fun _ _ => 1
  have hcol1 : ∀ c : koszulIdx q 1,
      ∃ v : (G.term 1).Idx → Poly K n,
        ((G.d 0).map (MvPolynomial.map ι)).mulVec v uG = (koszulD yLift 0) () c := by
    intro c
    have hmem : (koszulD yLift 0) () c ∈ Ideal.ofList (List.ofFn yLift) := by
      rw [koszulD_imD0]
      exact ⟨Pi.single c 1, by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    have hle : Ideal.ofList (List.ofFn yLift) ≤ J.map (MvPolynomial.map ι) := by
      rw [Ideal.ofList, Ideal.span_le]
      intro p hp
      simp only [List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      exact hyLift j
    exact baseChange_imD0_subset ι G _ (hle hmem)
  choose v1 hv1 using hcol1
  let φ1 : Matrix (G.term 1).Idx (koszulIdx q 1) (Poly K n) := Matrix.of fun r c => v1 c r
  have hcomm0 : ((G.d 0).map (MvPolynomial.map ι)) * φ1 = φ0 * koszulD yLift 0 := by
    apply Matrix.ext; intro r c
    have hr : r = uG := hsubG.elim r uG
    subst hr
    have hL : (((G.d 0).map (MvPolynomial.map ι)) * φ1) uG c =
        ((G.d 0).map (MvPolynomial.map ι)).mulVec (v1 c) uG := by
      simp [φ1, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hR : (φ0 * koszulD yLift 0) uG c = (koszulD yLift 0) () c := by
      change ∑ x : Unit, (1 : Poly K n) * koszulD yLift 0 x c = koszulD yLift 0 () c
      rw [Finset.univ_unique, Finset.sum_singleton, one_mul]
    rw [hL, hR, hv1 c]
  let build : (i : ℕ) →
      { p : Matrix (G.term i).Idx (koszulIdx q i) (Poly K n) ×
            Matrix (G.term (i + 1)).Idx (koszulIdx q (i + 1)) (Poly K n) //
        ((G.d i).map (MvPolynomial.map ι)) * p.2 = p.1 * koszulD yLift i } :=
    Nat.rec ⟨(φ0, φ1), hcomm0⟩ fun i prev =>
      let φi := prev.1.2
      have hprev := prev.2
      have hlift : ∀ c : koszulIdx q (i + 2),
          ∃ w : (G.term (i + 2)).Idx → Poly K n,
            ((G.d (i + 1)).map (MvPolynomial.map ι)).mulVec w =
              fun r => (φi * koszulD yLift (i + 1)) r c := by
        intro c
        apply baseChange_exactPos ι G.toGradedFreeComplex G.exact_pos i
        funext r
        have hmul : ((G.d i).map (MvPolynomial.map ι)) * (φi * koszulD yLift (i + 1)) = 0 := by
          rw [← Matrix.mul_assoc, hprev, Matrix.mul_assoc, koszulD_sq yLift i, Matrix.mul_zero]
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hmul r) c
      let w := fun c => Classical.choose (hlift c)
      let φnext : Matrix (G.term (i + 2)).Idx (koszulIdx q (i + 2)) (Poly K n) :=
        Matrix.of fun r c => w c r
      ⟨(φi, φnext), by
        apply Matrix.ext; intro r c
        have hw := congrFun (Classical.choose_spec (hlift c)) r
        change ∑ x, ((G.d (i + 1)).map (MvPolynomial.map ι)) r x * w c x =
          (φi * koszulD yLift (i + 1)) r c
        exact hw⟩
  refine ⟨fun i => (build i).1.1, rfl, fun i => (build i).2⟩

/-- Helper for one homotopy subtraction step at degree `m`:
given a chain map `a` with `hmat * koszulD y m = a (m + 1)` and `a i = 0` for `i > m + 1`,
subtracting the homotopy `hmat` at degree `m` yields a chain map `a'` vanishing for all `i > m`
and preserving `a' 0` modulo `𝔪_R`. -/
private lemma homotopy_step {K : Type*} [Field K] {q : ℕ} {y : Fin q → Poly K q}
    (IdxP : ℕ → Type) [∀ i, Fintype (IdxP i)] [∀ i, DecidableEq (IdxP i)]
    (dP : ∀ i, Matrix (IdxP i) (IdxP (i + 1)) (Poly K q))
    (hdP_sq : ∀ i, dP i * dP (i + 1) = 0)
    (hdP_min0 : IsMinimalMat (dP 0))
    (m : ℕ)
    (a : ∀ i, Matrix (IdxP i) (koszulIdx q i) (Poly K q))
    (hcomm : ∀ i, dP i * a (i + 1) = a i * koszulD y i)
    (hvan : ∀ i, m + 1 < i → a i = 0)
    (ha0 : ∃ b₀, MvPolynomial.constantCoeff (a 0 b₀ ()) ≠ 0)
    (hmat : Matrix (IdxP (m + 1)) (koszulIdx q m) (Poly K q))
    (hhmat : hmat * koszulD y m = a (m + 1)) :
    ∃ a' : ∀ i, Matrix (IdxP i) (koszulIdx q i) (Poly K q),
      (∀ i, dP i * a' (i + 1) = a' i * koszulD y i) ∧
      (∀ i, m < i → a' i = 0) ∧
      (∃ b₀, MvPolynomial.constantCoeff (a' 0 b₀ ()) ≠ 0) := by
  classical
  let a' : ∀ i, Matrix (IdxP i) (koszulIdx q i) (Poly K q) := fun i =>
    if h1 : i = m + 1 then 0
    else if h2 : i = m then cast (by rw [h2]) (a m - dP m * hmat)
    else a i
  have ha'_succ : a' (m + 1) = 0 := by simp [a']
  have ha'_m : a' m = a m - dP m * hmat := by simp [a']
  have ha'_other : ∀ i, i ≠ m + 1 → i ≠ m → a' i = a i := by
    intro i h1 h2; simp [a', h1, h2]
  refine ⟨a', ?_, ?_, ?_⟩
  · intro i
    by_cases hi1 : i = m
    · subst hi1
      rw [ha'_succ, ha'_m, Matrix.mul_zero, Matrix.sub_mul, Matrix.mul_assoc, hhmat,
        hcomm i, sub_self]
    · by_cases hi2 : i = m + 1
      · subst hi2
        rw [ha'_succ, Matrix.zero_mul, ha'_other (m + 2) (by omega) (by omega),
          hvan (m + 2) (by omega), Matrix.mul_zero]
      · by_cases hi3 : i + 1 = m
        · rw [ha'_other i hi2 hi1]
          have ha'_ip1 : a' (i + 1) = cast (by rw [hi3]) (a m - dP m * hmat) := by
            have hne : ¬(m = m + 1) := by omega
            simp only [a', hi3, hne, ↓reduceDIte]
          rw [ha'_ip1]
          have hstep : ∀ (t : ℕ) (ht : i + 1 = t)
              (hmat' : Matrix (IdxP (t + 1)) (koszulIdx q t) (Poly K q)),
              dP i * cast (by rw [ht]) (a t - dP t * hmat') = a i * koszulD y i := by
            intro t ht hmat'
            subst ht
            rw [cast_eq, Matrix.mul_sub, ← Matrix.mul_assoc, hdP_sq i, Matrix.zero_mul, sub_zero,
              hcomm i]
          exact hstep m hi3 hmat
        · rw [ha'_other i hi2 hi1, ha'_other (i + 1) (by omega) hi3, hcomm i]
  · intro i hi
    by_cases h1 : i = m + 1
    · subst h1; exact ha'_succ
    · rw [ha'_other i h1 (by omega)]
      exact hvan i (by omega)
  · obtain ⟨b₀, hb₀⟩ := ha0
    refine ⟨b₀, ?_⟩
    by_cases hm0 : m = 0
    · subst hm0
      rw [ha'_m, Matrix.sub_apply, map_sub]
      have hmin_mul : MvPolynomial.constantCoeff ((dP 0 * hmat) b₀ ()) = 0 := by
        simp only [Matrix.mul_apply, map_sum, map_mul]
        apply Finset.sum_eq_zero
        intro x _
        rw [hdP_min0 b₀ x, zero_mul]
      rw [hmin_mul, sub_zero]
      exact hb₀
    · rw [ha'_other 0 (by omega) (Ne.symm hm0)]
      exact hb₀

/-- Descending dual-Koszul homotopy lemma over `R = Poly K q`. -/
private lemma dual_koszul_descent {K : Type*} [Field K] {q : ℕ}
    {y : Fin q → Poly K q}
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Poly K q) (List.ofFn y))
    (IdxP : ℕ → Type) [∀ i, Fintype (IdxP i)] [∀ i, DecidableEq (IdxP i)]
    (dP : ∀ i, Matrix (IdxP i) (IdxP (i + 1)) (Poly K q))
    (hdP_sq : ∀ i, dP i * dP (i + 1) = 0)
    (hdP_min0 : IsMinimalMat (dP 0)) :
    ∀ (j : ℕ), j < q →
      ∀ (a : ∀ i, Matrix (IdxP i) (koszulIdx q i) (Poly K q)),
        (∀ i, dP i * a (i + 1) = a i * koszulD y i) →
        (∀ i, j < i → a i = 0) →
        (∃ b₀, MvPolynomial.constantCoeff (a 0 b₀ ()) ≠ 0) →
        False := by
  classical
  have hdual := (koszulD_dual_exact_and_top hreg).1
  intro j
  induction j with
  | zero =>
    intro h0q a hcomm hvan ⟨b₀, hb₀⟩
    have ha1 : a 1 = 0 := hvan 1 Nat.zero_lt_one
    have h0 : a 0 * koszulD y 0 = 0 := by
      rw [← hcomm 0, ha1, Matrix.mul_zero]
    have hrow : Matrix.vecMul (fun c => a 0 b₀ c) (koszulD y 0) = 0 :=
      (mul_eq_zero_of_rows_vecMul (a 0) (koszulD y 0)).mp h0 b₀
    have hzero : (fun c => a 0 b₀ c) = 0 := hdual 0 h0q _ hrow
    have hval : a 0 b₀ () = 0 := congrFun hzero ()
    rw [hval, map_zero] at hb₀
    exact hb₀ rfl
  | succ j' ih =>
    intro hjq a hcomm hvan ha0
    have ha_next : a (j' + 2) = 0 := hvan (j' + 2) (by omega)
    have hcocyc : a (j' + 1) * koszulD y (j' + 1) = 0 := by
      rw [← hcomm (j' + 1), ha_next, Matrix.mul_zero]
    have hrow_lift : ∀ r : IdxP (j' + 1),
        ∃ β : koszulIdx q j' → Poly K q, Matrix.vecMul β (koszulD y j') = fun c => a (j' + 1) r c := by
      intro r
      have hrow := (mul_eq_zero_of_rows_vecMul (a (j' + 1)) (koszulD y (j' + 1))).mp hcocyc r
      exact hdual (j' + 1) hjq _ hrow
    choose hrow hhrow using hrow_lift
    let hmat : Matrix (IdxP (j' + 1)) (koszulIdx q j') (Poly K q) := Matrix.of fun r c => hrow r c
    have hhmat : hmat * koszulD y j' = a (j' + 1) := by
      apply Matrix.ext; intro r c
      simpa [hmat, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (hhrow r) c
    obtain ⟨a', ha'_comm, ha'_van, ha'_0⟩ :=
      homotopy_step IdxP dP hdP_sq hdP_min0 j' a hcomm hvan ha0 hmat hhmat
    exact ih (by omega) a' ha'_comm ha'_van ha'_0

/-- **Lemma 2.1 (`detect`):**
Let `J ⊂ S` be a homogeneous ideal, `G` a graded free resolution of `S/J` with `G₀ = S(-0)`,
`P` a minimal complex of finite graded free `S`-modules, and `η : G → P` a homogeneous chain map
sending `1 ∈ G₀` to a vector nonzero modulo `𝔪 P₀`. For any `q ≥ 1` and any linear `q`-plane
section `sec : LinearSectionData k n J q` with homogeneous `R`-regular sequence `y₁, ..., y_q ∈ J_K R`,
we have `η_q ⊗_S R/(y₁, ..., y_q) ≠ 0`. -/
theorem lemma_detect {k : Type*} [Field k] {n q : ℕ} (hq : 1 ≤ q)
    {J : Ideal (Poly k n)}
    (G : IdealFreeRes k n J)
    (P : GradedFreeComplex k n) (hP_min : P.IsMinimal)
    {δ : ℤ} (η : GradedChainMap G.toGradedFreeComplex P δ)
    (hη0 : ∃ b₀ : (P.term 0).Idx,
      MvPolynomial.constantCoeff
        (η.f 0 b₀ (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ())) ≠ 0)
    (sec : LinearSectionData k n J q) :
    mapModSectionNonzero η sec := by
  classical
  intro hzero
  -- Lift each `sec.y j` to `yLift j ∈ J.map (MvPolynomial.map sec.ι)`
  have hlift_y : ∀ j : Fin q,
      ∃ yLift : Poly sec.K n, yLift ∈ J.map (MvPolynomial.map sec.ι) ∧ sec.π yLift = sec.y j := by
    intro j
    exact (Ideal.mem_map_iff_of_surjective sec.π.toRingHom sec.π_surj).mp (sec.y_mem j)
  choose yLift hyLift_mem hyLift_eq using hlift_y
  -- Lift `K_{S_K}(yLift)` to `G_K`
  obtain ⟨φ, hφ0, hφ_comm⟩ := liftKoszulToRes G sec.K sec.ι yLift hyLift_mem
  have hcomp_y : sec.π.toRingHom ∘ yLift = sec.y := funext hyLift_eq
  -- Base-change `φ` to `R = Poly sec.K q` and compose with `η ⊗_S R` (ZERO casts!)
  let a : ∀ i, Matrix (P.term i).Idx (koszulIdx q i) (Poly sec.K q) := fun i =>
    ((η.f i).map sec.ringHom) * ((φ i).map sec.π.toRingHom)
  let dPR : ∀ i, Matrix (P.term i).Idx (P.term (i + 1)).Idx (Poly sec.K q) := fun i =>
    (P.d i).map sec.ringHom
  have hdPR_sq : ∀ i, dPR i * dPR (i + 1) = 0 := fun i => by
    apply Matrix.ext; intro r c
    have h := congrFun (congrFun (congrArg (Matrix.map · sec.ringHom) (P.d_sq i)) r) c
    rw [Matrix.map_mul] at h
    simpa [dPR] using h
  have hdPR_min0 : IsMinimalMat (dPR 0) := fun r c => by
    simp only [dPR, Matrix.map_apply, sec.constantCoeff_ringHom, hP_min 0 r c, map_zero]
  have ha_comm : ∀ i, dPR i * a (i + 1) = a i * koszulD sec.y i := by
    intro i
    have hηc : dPR i * ((η.f (i + 1)).map sec.ringHom) =
        ((η.f i).map sec.ringHom) * ((G.d i).map sec.ringHom) := by
      have h := congrArg (Matrix.map · sec.ringHom) (η.comm i)
      rw [Matrix.map_mul, Matrix.map_mul] at h
      exact h
    have hφc : ((G.d i).map sec.ringHom) * ((φ (i + 1)).map sec.π.toRingHom) =
        ((φ i).map sec.π.toRingHom) * koszulD sec.y i := by
      have h1 := congrArg (Matrix.map · sec.π.toRingHom) (hφ_comm i)
      rw [Matrix.map_mul, Matrix.map_mul, koszulD_map, hcomp_y] at h1
      have hG : ((G.d i).map (MvPolynomial.map sec.ι)).map sec.π.toRingHom =
          (G.d i).map sec.ringHom := by apply Matrix.ext; intro r c; rfl
      rw [hG] at h1
      exact h1
    change dPR i * (((η.f (i + 1)).map sec.ringHom) * ((φ (i + 1)).map sec.π.toRingHom)) =
      (((η.f i).map sec.ringHom) * ((φ i).map sec.π.toRingHom)) * koszulD sec.y i
    rw [← Matrix.mul_assoc, hηc, Matrix.mul_assoc, hφc, ← Matrix.mul_assoc]
  -- At degree `0`, `a 0` is nonzero modulo `𝔪_R`
  have ha0_ne : ∃ b₀ : (P.term 0).Idx, MvPolynomial.constantCoeff (a 0 b₀ ()) ≠ 0 := by
    obtain ⟨b₀, hb₀⟩ := hη0
    refine ⟨b₀, ?_⟩
    set uG : (G.term 0).Idx := cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()
    have hsubG : Subsingleton (G.term 0).Idx := by
      rw [G.term_zero]; change Subsingleton Unit; infer_instance
    have hunivG : (Finset.univ : Finset (G.term 0).Idx) = {uG} := by
      ext x; simp [hsubG.elim x uG]
    have ha0_val : a 0 b₀ () = sec.ringHom (η.f 0 b₀ uG) := by
      simp only [a, Matrix.mul_apply, hunivG, Finset.sum_singleton, Matrix.map_apply, hφ0,
        map_one, mul_one]
    rw [ha0_val, sec.constantCoeff_ringHom]
    exact fun h => hb₀ (sec.ι.injective (by simpa using h))
  -- From `hzero`, every entry of `a q` lies in `Ideal.ofList (List.ofFn sec.y)`
  have haq_mem : ∀ (r : (P.term q).Idx) (c : koszulIdx q q),
      a q r c ∈ Ideal.ofList (List.ofFn sec.y) := by
    intro r c
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmul : (a q).map (Ideal.Quotient.mk (Ideal.ofList (List.ofFn sec.y))) = 0 := by
      dsimp [a]
      rw [Matrix.map_mul]
      have hηq : ((η.f q).map sec.ringHom).map (Ideal.Quotient.mk (Ideal.ofList (List.ofFn sec.y))) = 0 := by
        have hcomp : ((η.f q).map sec.ringHom).map (Ideal.Quotient.mk (Ideal.ofList (List.ofFn sec.y))) =
            (η.f q).map sec.quotHom := by apply Matrix.ext; intro r' c'; rfl
        rw [hcomp, hzero]
      rw [hηq, Matrix.zero_mul]
    simpa [Matrix.map_apply] using congrFun (congrFun hmul r) c
  -- Step `q`: kill `a q` via top-degree dual Koszul coboundary characterization + `homotopy_step`!
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have htop_dual := (koszulD_dual_exact_and_top sec.y_reg).2
  have hrow_top : ∀ r : (P.term (m + 1)).Idx,
      ∃ β : koszulIdx (m + 1) m → Poly sec.K (m + 1),
        Matrix.vecMul β (koszulD sec.y m) = fun c => a (m + 1) r c := fun r =>
    (htop_dual (fun c => a (m + 1) r c)).mp (haq_mem r (koszulTop (m + 1)))
  choose htop hhtop using hrow_top
  let hmat : Matrix (P.term (m + 1)).Idx (koszulIdx (m + 1) m) (Poly sec.K (m + 1)) :=
    Matrix.of fun r c => htop r c
  have hhmat : hmat * koszulD sec.y m = a (m + 1) := by
    apply Matrix.ext; intro r c
    simpa [hmat, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (hhtop r) c
  have ha_van : ∀ i, m + 1 < i → a i = 0 := by
    intro i hi
    have hemp : IsEmpty (koszulIdx (m + 1) i) := koszulIdx_isEmpty_gt (m + 1) i hi
    apply Matrix.ext; intro r c; exact (hemp.false c).elim
  obtain ⟨a', ha'_comm, ha'_van, ha'_0⟩ :=
    homotopy_step (fun i => (P.term i).Idx) dPR hdPR_sq hdPR_min0 m a ha_comm ha_van ha0_ne hmat hhmat
  exact dual_koszul_descent sec.y_reg (fun i => (P.term i).Idx) dPR hdPR_sq hdPR_min0 m (by omega)
    a' ha'_comm ha'_van ha'_0

end McCulloughShift
