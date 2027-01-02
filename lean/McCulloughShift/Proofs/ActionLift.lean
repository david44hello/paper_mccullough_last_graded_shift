-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import McCulloughShift.Proofs.Detect

/-!
# Action Lift `μ : G ⊗_S F → F`, Reversed Dual `P`, and Theorem 1.1 (`last`)

This file constructs:
1. Homogeneous degree projection `vecHomogProj` and graded lifting for exact complexes
   (`graded_exactPos`).
2. The internal-degree-zero chain map `μ : G ⊗_S F → F` lifting the action of `S / J` on `M`
   whenever `J ≤ Module.annihilator (Poly k n) M`.
3. The reversed dual minimal complex `P_i = Hom_S(F_{p - i}, S)` (zero for `i > p`) and the
   comparison chain map `η(φ) : G → P` of internal degree `-d` associated to any degree-`(-d)`
   dual functional `φ : F_p → S` (used both in Theorem 1.1 and in Corollary 3.1).
4. **Theorem 1.1 (`theorem_last`):** For every `0 ≤ q` admitting a linear `q`-plane section for `J`
   (including `q = 0` unconditionally), we prove BOTH `q ≤ p` (without Auslander–Buchsbaum!) and
   `T_p(M) ≤ T_{p - q}(M) + T_q(S / J)`.
-/

@[expose] public section
noncomputable section

namespace McCulloughShift

section HomogeneousProjection

variable {k : Type*} [Field k] {n : ℕ}

private lemma finsupp_degree_add {α : Type*} (a b : α →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  change (a + b).sum (fun _ n => n) = a.sum (fun _ n => n) + b.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- Homogeneous component of a product when the left factor is `dA`-homogeneous:
`homogeneousComponent t (f * g) = f * homogeneousComponent (t - dA) g` for `dA ≤ t`, and `0`
for `t < dA`. -/
lemma homogeneousComponent_mul_of_isHomogeneous {f g : Poly k n} {dA t : ℕ}
    (hf : f.IsHomogeneous dA) :
    MvPolynomial.homogeneousComponent t (f * g) =
      if dA ≤ t then f * MvPolynomial.homogeneousComponent (t - dA) g else 0 := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hmt hle hle
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hx1 : x.1.degree = dA
    · have hx2 : x.2.degree = t - dA := by
        have hdeg : x.1.degree + x.2.degree = m.degree := by
          rw [← hx]; exact (finsupp_degree_add x.1 x.2).symm
        omega
      simp only [hx2, ↓reduceIte]
    · have h0 : f.coeff x.1 = 0 := hf.coeff_eq_zero hx1
      simp [h0]
  · rw [MvPolynomial.coeff_mul]
    change ∑ x ∈ Finset.antidiagonal m, f.coeff x.1 * g.coeff x.2 = 0
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = m.degree := by
      rw [← hx]; exact (finsupp_degree_add x.1 x.2).symm
    have hne : x.1.degree ≠ dA := by omega
    rw [hf.coeff_eq_zero hne, zero_mul]
  · symm
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hx1 : x.1.degree = dA
    · have hx2 : x.2.degree ≠ t - dA := by
        have hdeg : x.1.degree + x.2.degree = m.degree := by
          rw [← hx]; exact (finsupp_degree_add x.1 x.2).symm
        omega
      simp only [hx2, ↓reduceIte, mul_zero]
    · rw [hf.coeff_eq_zero hx1, zero_mul]
  · rfl

/-- Project a vector `v : V.Idx → Poly k n` onto its degree-`m` homogeneous component. -/
def vecHomogProj (V : GradedFreeMod k n) (m : ℤ) (v : V.Idx → Poly k n) : V.Idx → Poly k n :=
  fun a => if 0 ≤ m - V.shift a then MvPolynomial.homogeneousComponent (m - V.shift a).toNat (v a) else 0

lemma vecHomogProj_homog (V : GradedFreeMod k n) (m : ℤ) (v : V.Idx → Poly k n) (a : V.Idx) :
    PolyHomogInt (vecHomogProj V m v a) (m - V.shift a) := by
  unfold vecHomogProj PolyHomogInt
  split_ifs with h
  · exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
  · rfl

lemma vecHomogProj_eq_self (V : GradedFreeMod k n) (m : ℤ) (v : V.Idx → Poly k n)
    (hv : ∀ a, PolyHomogInt (v a) (m - V.shift a)) :
    vecHomogProj V m v = v := by
  funext a
  unfold vecHomogProj
  by_cases h : 0 ≤ m - V.shift a
  · simp only [h, ↓reduceIte]
    have ha : (v a).IsHomogeneous (m - V.shift a).toNat := by
      have := hv a; unfold PolyHomogInt at this; simpa only [h, ↓reduceIte] using this
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hd
    · rfl
    · exact (ha.coeff_eq_zero hd).symm
  · simp only [h, ↓reduceIte]
    have ha : v a = 0 := by
      have := hv a; unfold PolyHomogInt at this; simpa only [h, ↓reduceIte] using this
    exact ha.symm

lemma vecHomogProj_mulVec {V W : GradedFreeMod k n} {A : Matrix W.Idx V.Idx (Poly k n)}
    (hA : IsHomogMat V W 0 A) (m : ℤ) (v : V.Idx → Poly k n) :
    vecHomogProj W m (A.mulVec v) = A.mulVec (vecHomogProj V m v) := by
  funext b
  simp only [vecHomogProj, Matrix.mulVec, dotProduct]
  by_cases hmW : 0 ≤ m - W.shift b
  · simp only [hmW, ↓reduceIte, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hba := hA b a
    simp only [add_zero] at hba
    by_cases hVW : 0 ≤ V.shift a - W.shift b
    · unfold PolyHomogInt at hba
      simp only [hVW, ↓reduceIte] at hba
      rw [homogeneousComponent_mul_of_isHomogeneous hba]
      by_cases hmV : 0 ≤ m - V.shift a
      · have hle : (V.shift a - W.shift b).toNat ≤ (m - W.shift b).toNat := by omega
        have hsub : (m - W.shift b).toNat - (V.shift a - W.shift b).toNat = (m - V.shift a).toNat := by
          omega
        simp only [hle, hmV, ↓reduceIte, hsub]
      · have hlt : ¬((V.shift a - W.shift b).toNat ≤ (m - W.shift b).toNat) := by omega
        simp only [hlt, hmV, ↓reduceIte, mul_zero]
    · unfold PolyHomogInt at hba
      simp only [hVW, ↓reduceIte] at hba
      rw [hba, zero_mul, map_zero, zero_mul]
  · simp only [hmW, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have hba := hA b a
    simp only [add_zero] at hba
    by_cases hVW : 0 ≤ V.shift a - W.shift b
    · have hmV : ¬(0 ≤ m - V.shift a) := by omega
      simp only [hmV, ↓reduceIte, mul_zero]
    · unfold PolyHomogInt at hba
      simp only [hVW, ↓reduceIte] at hba
      rw [hba, zero_mul]

/-- Homogeneous lifting in positive degrees for any exact `GradedFreeComplex`. -/
lemma graded_exactPos (C : GradedFreeComplex k n) (hC : C.ExactPos)
    (i : ℕ) (m : ℤ) (v : (C.term (i + 1)).Idx → Poly k n)
    (hv_hom : ∀ a, PolyHomogInt (v a) (m - (C.term (i + 1)).shift a))
    (hv_cyc : (C.d i).mulVec v = 0) :
    ∃ w : (C.term (i + 2)).Idx → Poly k n,
      (∀ c, PolyHomogInt (w c) (m - (C.term (i + 2)).shift c)) ∧
      (C.d (i + 1)).mulVec w = v := by
  obtain ⟨w₀, hw₀⟩ := hC i v hv_cyc
  refine ⟨vecHomogProj (C.term (i + 2)) m w₀, vecHomogProj_homog _ _ _, ?_⟩
  rw [← vecHomogProj_mulVec (C.d_homog (i + 1)) m w₀, hw₀, vecHomogProj_eq_self _ _ _ hv_hom]

private lemma isHomogMat_smul {V W : GradedFreeMod k n} {δ₁ δ₂ : ℤ} {p : Poly k n}
    {A : Matrix W.Idx V.Idx (Poly k n)}
    (hp : PolyHomogInt p δ₁) (hA : IsHomogMat V W δ₂ A) :
    IsHomogMat V W (δ₁ + δ₂) (p • A) := by
  intro b a
  have heq : V.shift a - W.shift b + (δ₁ + δ₂) = δ₁ + (V.shift a - W.shift b + δ₂) := by ring
  rw [heq]
  exact polyHomogInt_mul hp (hA b a)

private lemma isHomogMat_mul {U V W : GradedFreeMod k n} {δ₁ δ₂ : ℤ}
    {A : Matrix W.Idx V.Idx (Poly k n)} {B : Matrix V.Idx U.Idx (Poly k n)}
    (hA : IsHomogMat V W δ₁ A) (hB : IsHomogMat U V δ₂ B) :
    IsHomogMat U W (δ₁ + δ₂) (A * B) := by
  intro c a
  apply polyHomogInt_sum
  intro b _
  have heq : U.shift a - W.shift c + (δ₁ + δ₂) =
      (V.shift b - W.shift c + δ₁) + (U.shift a - V.shift b + δ₂) := by ring
  rw [heq]
  exact polyHomogInt_mul (hA c b) (hB b a)

private lemma isHomogMat_sum {ι : Type*} {V W : GradedFreeMod k n} {δ : ℤ}
    (S : Finset ι) (A : ι → Matrix W.Idx V.Idx (Poly k n))
    (hA : ∀ x ∈ S, IsHomogMat V W δ (A x)) :
    IsHomogMat V W δ (∑ x ∈ S, A x) := by
  intro b a
  simp only [Matrix.sum_apply]
  exact polyHomogInt_sum S (fun x => A x b a) _ (fun x hx => hA x hx b a)

end HomogeneousProjection

section DegreeTransport

variable {k : Type*} [Field k] {n : ℕ}

/-- Transport a basis index of a graded free complex along an equality of homological degrees. -/
def GradedFreeComplex.castIdx (C : GradedFreeComplex k n) {i j : ℕ} (h : i = j)
    (x : (C.term i).Idx) : (C.term j).Idx :=
  h ▸ x

/-- Transport the row index of a matrix along an equality of homological degrees. -/
def GradedFreeComplex.castRows (C : GradedFreeComplex k n) {i j : ℕ} {β R : Type*} (h : i = j)
    (A : Matrix (C.term i).Idx β R) : Matrix (C.term j).Idx β R :=
  h ▸ A

@[simp] lemma GradedFreeComplex.castIdx_rfl (C : GradedFreeComplex k n) {i : ℕ}
    (x : (C.term i).Idx) : C.castIdx rfl x = x := rfl

@[simp] lemma GradedFreeComplex.castIdx_castIdx (C : GradedFreeComplex k n) {i j l : ℕ}
    (h1 : i = j) (h2 : j = l) (x : (C.term i).Idx) :
    C.castIdx h2 (C.castIdx h1 x) = C.castIdx (h1.trans h2) x := by
  subst h1; subst h2; rfl

@[simp] lemma GradedFreeComplex.shift_castIdx (C : GradedFreeComplex k n) {i j : ℕ}
    (h : i = j) (x : (C.term i).Idx) :
    (C.term j).shift (C.castIdx h x) = (C.term i).shift x := by
  subst h; rfl

@[simp] lemma GradedFreeComplex.castRows_rfl (C : GradedFreeComplex k n) {i : ℕ} {β R : Type*}
    (A : Matrix (C.term i).Idx β R) : C.castRows rfl A = A := rfl

@[simp] lemma GradedFreeComplex.castRows_castRows (C : GradedFreeComplex k n) {i j l : ℕ}
    {β R : Type*} (h1 : i = j) (h2 : j = l) (A : Matrix (C.term i).Idx β R) :
    C.castRows h2 (C.castRows h1 A) = C.castRows (h1.trans h2) A := by
  subst h1; subst h2; rfl

lemma GradedFreeComplex.castRows_apply (C : GradedFreeComplex k n) {i j : ℕ} {β R : Type*}
    (h : i = j) (A : Matrix (C.term i).Idx β R) (r : (C.term j).Idx) (c : β) :
    C.castRows h A r c = A (C.castIdx h.symm r) c := by
  subst h; rfl

lemma GradedFreeComplex.castRows_homog (C : GradedFreeComplex k n) {V : GradedFreeMod k n}
    {i j : ℕ} {δ : ℤ} (h : i = j) {A : Matrix (C.term i).Idx V.Idx (Poly k n)}
    (hA : IsHomogMat V (C.term i) δ A) :
    IsHomogMat V (C.term j) δ (C.castRows h A) := by
  subst h; exact hA

lemma GradedFreeComplex.castRows_mul (C : GradedFreeComplex k n) {i j : ℕ} {β γ R : Type*}
    [Fintype β] [Semiring R] (h : i = j)
    (A : Matrix (C.term i).Idx β R) (B : Matrix β γ R) :
    C.castRows h (A * B) = C.castRows h A * B := by
  subst h; rfl

lemma GradedFreeComplex.castRows_smul (C : GradedFreeComplex k n) {i j : ℕ} {β R S : Type*}
    [SMul S R] (h : i = j) (s : S) (A : Matrix (C.term i).Idx β R) :
    C.castRows h (s • A) = s • C.castRows h A := by
  subst h; rfl

lemma GradedFreeComplex.castRows_add (C : GradedFreeComplex k n) {i j : ℕ} {β R : Type*}
    [Add R] (h : i = j) (A B : Matrix (C.term i).Idx β R) :
    C.castRows h (A + B) = C.castRows h A + C.castRows h B := by
  subst h; rfl

lemma GradedFreeComplex.castRows_sum (C : GradedFreeComplex k n) {ι : Type*}
    {i j : ℕ} {β R : Type*} [AddCommMonoid R] (h : i = j)
    (s : Finset ι) (A : ι → Matrix (C.term i).Idx β R) :
    C.castRows h (∑ x ∈ s, A x) = ∑ x ∈ s, C.castRows h (A x) := by
  subst h; rfl

lemma GradedFreeComplex.castRows_map (C : GradedFreeComplex k n) {i j : ℕ} {β R S : Type*}
    (h : i = j) (f : R → S) (A : Matrix (C.term i).Idx β R) :
    (C.castRows h A).map f = C.castRows h (A.map f) := by
  subst h; rfl

lemma GradedFreeComplex.d_mul_castRows (C : GradedFreeComplex k n) {i₁ i₂ j : ℕ} {β : Type*}
    (hi : i₁ = i₂) (hj : j = i₁ + 1) (A : Matrix (C.term j).Idx β (Poly k n)) :
    C.d i₂ * C.castRows (hj.trans (congrArg (· + 1) hi)) A =
      C.castRows hi (C.d i₁ * C.castRows hj A) := by
  subst hi; subst hj; rfl

end DegreeTransport

section ActionLiftAndDual

variable {k : Type*} [Field k] {n : ℕ}

/-- Existence of an internal-degree-zero chain map `μ : G ⊗_S F → F` lifting the action of
`S / J` on `M` when `J ≤ Module.annihilator (Poly k n) M`.
Represented as matrices `μ r s a : F_s → F_{r + s}` (homogeneous of degree `(G.term r).shift a`). -/
theorem exists_action_lift {M : Type*} [AddCommGroup M] [Module (Poly k n) M]
    {J : Ideal (Poly k n)} (hJ : J ≤ Module.annihilator (Poly k n) M)
    (F : GradedFreeResolution (k := k) (n := n) M) (G : IdealFreeRes k n J) :
    ∃ μ : ∀ (r s : ℕ) (_a : (G.term r).Idx),
        Matrix (F.term (r + s)).Idx (F.term s).Idx (Poly k n),
      (∀ r s a, IsHomogMat (F.term s) (F.term (r + s)) ((G.term r).shift a) (μ r s a)) ∧
      (∀ s (u : (G.term 0).Idx),
        μ 0 s u = F.castRows (Nat.zero_add s).symm
          (1 : Matrix (F.term s).Idx (F.term s).Idx (Poly k n))) ∧
      (∀ r a, F.d r * μ (r + 1) 0 a = ∑ a' : (G.term r).Idx, (G.d r a' a) • μ r 0 a') ∧
      (∀ r s a,
        F.d (r + s + 1) * F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega)
            (μ (r + 1) (s + 1) a) =
          (∑ a' : (G.term r).Idx, (G.d r a' a) •
            F.castRows (show r + (s + 1) = r + s + 1 by omega) (μ r (s + 1) a')) +
          ((-1 : Poly k n) ^ (r + 1)) •
            (F.castRows (show r + 1 + s = r + s + 1 by omega) (μ (r + 1) s a) * F.d s)) := by
  classical
  have hG0_shift : ∀ u : (G.term 0).Idx, (G.term 0).shift u = 0 := by
    have h0 := G.term_zero
    intro u; revert u; rw [h0]; intro _; rfl
  -- Helper: lift a homogeneous matrix `T : F_s → F_{t+1}` with `F.d t * T = 0`
  have liftMatPos : ∀ (t s : ℕ) (δ : ℤ)
      (T : Matrix (F.term (t + 1)).Idx (F.term s).Idx (Poly k n)),
      IsHomogMat (F.term s) (F.term (t + 1)) δ T →
      F.d t * T = 0 →
      ∃ U : Matrix (F.term (t + 2)).Idx (F.term s).Idx (Poly k n),
        IsHomogMat (F.term s) (F.term (t + 2)) δ U ∧ F.d (t + 1) * U = T := by
    intro t s δ T hT_hom hT_cyc
    have hcol : ∀ b : (F.term s).Idx,
        ∃ w : (F.term (t + 2)).Idx → Poly k n,
          (∀ c, PolyHomogInt (w c) ((F.term s).shift b + δ - (F.term (t + 2)).shift c)) ∧
          (F.d (t + 1)).mulVec w = fun r => T r b := by
      intro b
      apply graded_exactPos F.toGradedFreeComplex F.exact_pos t ((F.term s).shift b + δ)
        (fun r => T r b)
      · intro r
        have := hT_hom r b
        have heq : (F.term s).shift b + δ - (F.term (t + 1)).shift r =
            (F.term s).shift b - (F.term (t + 1)).shift r + δ := by ring
        rw [heq]; exact this
      · funext r
        have hrb : (F.d t * T) r b = 0 := by rw [hT_cyc]; rfl
        simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using hrb
    choose w hw_hom hw_eq using hcol
    refine ⟨Matrix.of fun c b => w b c, ?_, ?_⟩
    · intro c b
      have heq : (F.term s).shift b - (F.term (t + 2)).shift c + δ =
          (F.term s).shift b + δ - (F.term (t + 2)).shift c := by ring
      rw [heq]; exact hw_hom b c
    · refine Matrix.ext fun r b => ?_
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hw_eq b) r
  -- Helper at `r = 0, s = 0`
  have liftDeg1Zero : ∀ (a : (G.term 1).Idx),
      ∃ U : Matrix (F.term 1).Idx (F.term 0).Idx (Poly k n),
        IsHomogMat (F.term 0) (F.term 1) ((G.term 1).shift a) U ∧
        F.d 0 * U = ∑ a' : (G.term 0).Idx, (G.d 0 a' a) •
          F.castRows (Nat.zero_add 0).symm (1 : Matrix (F.term 0).Idx (F.term 0).Idx (Poly k n)) := by
    intro a
    set uG : (G.term 0).Idx := cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()
    have hsubG : Subsingleton (G.term 0).Idx := by
      rw [G.term_zero]; change Subsingleton Unit; infer_instance
    have hunivG : (Finset.univ : Finset (G.term 0).Idx) = {uG} := by
      ext x; simp [hsubG.elim x uG]
    have hmemJ : G.d 0 uG a ∈ J := by
      rw [G.image_d0]
      refine ⟨Pi.single a 1, ?_⟩
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, uG]
    have hcol : ∀ b : (F.term 0).Idx,
        ∃ w : (F.term 1).Idx → Poly k n,
          (∀ c, PolyHomogInt (w c) ((F.term 0).shift b + (G.term 1).shift a - (F.term 1).shift c)) ∧
          (F.d 0).mulVec w = (G.d 0 uG a) • Pi.single b 1 := by
      intro b
      have hker : (G.d 0 uG a) • Pi.single b (1 : Poly k n) ∈ LinearMap.ker F.aug := by
        rw [LinearMap.mem_ker, map_smul]
        exact Module.mem_annihilator.mp (hJ hmemJ) (F.aug (Pi.single b 1))
      rw [F.exact_zero, LinearMap.mem_range] at hker
      obtain ⟨w₀, hw₀⟩ := hker
      refine ⟨vecHomogProj (F.term 1) ((F.term 0).shift b + (G.term 1).shift a) w₀,
        vecHomogProj_homog _ _ _, ?_⟩
      rw [← vecHomogProj_mulVec (F.d_homog 0),
        show (F.d 0).mulVec w₀ = (G.d 0 uG a) • Pi.single b 1 from hw₀]
      apply vecHomogProj_eq_self
      intro b'
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs with hbb
      · subst hbb
        rw [mul_one]
        have hhom := G.d_homog 0 uG a
        rw [hG0_shift uG] at hhom
        have heq : (F.term 0).shift b' + (G.term 1).shift a - (F.term 0).shift b' =
            (G.term 1).shift a - 0 + 0 := by ring
        rw [heq]; exact hhom
      · rw [mul_zero]; exact polyHomogInt_zero _
    choose w hw_hom hw_eq using hcol
    refine ⟨Matrix.of fun c b => w b c, ?_, ?_⟩
    · intro c b
      have heq : (F.term 0).shift b - (F.term 1).shift c + (G.term 1).shift a =
          (F.term 0).shift b + (G.term 1).shift a - (F.term 1).shift c := by ring
      rw [heq]; exact hw_hom b c
    · refine Matrix.ext fun b' b => ?_
      rw [hunivG, Finset.sum_singleton]
      have h1 := congrFun (hw_eq b) b'
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, Matrix.smul_apply, GradedFreeComplex.castRows_rfl, Matrix.one_apply] at h1 ⊢
      simpa [mul_ite, eq_comm] using h1
  -- `Row r` packages the `r`-th row `s ↦ μ r s` and its homogeneity
  let Row (r : ℕ) :=
    { row : ∀ (s : ℕ) (a : (G.term r).Idx), Matrix (F.term (r + s)).Idx (F.term s).Idx (Poly k n) //
      ∀ s a, IsHomogMat (F.term s) (F.term (r + s)) ((G.term r).shift a) (row s a) }
  let row0 : Row 0 :=
    ⟨fun s _ => F.castRows (Nat.zero_add s).symm (1 : Matrix (F.term s).Idx (F.term s).Idx (Poly k n)), by
      intro s u
      rw [hG0_shift u]
      apply F.castRows_homog (Nat.zero_add s).symm
      intro c b
      rw [Matrix.one_apply, add_zero]
      split_ifs with h
      · subst h; rw [sub_self]; exact polyHomogInt_one
      · exact polyHomogInt_zero _⟩
  -- Build `Row (r + 1)` from `Row r` using `Nat.rec` on `s` (avoiding `let rec` inside tactic blocks)
  have buildNext : ∀ (r : ℕ) (Rr : Row r),
      (∀ a, ∃ U : Matrix (F.term (r + 1)).Idx (F.term 0).Idx (Poly k n),
        IsHomogMat (F.term 0) (F.term (r + 1)) ((G.term (r + 1)).shift a) U ∧
        F.d r * U = ∑ a', (G.d r a' a) • Rr.1 0 a') →
      (∀ s a,
        ∑ a' : (G.term r).Idx, (G.d r a' a) •
          (F.d (r + s) * F.castRows (show r + (s + 1) = r + s + 1 by omega) (Rr.1 (s + 1) a')) =
          ((-1 : Poly k n) ^ r) • ∑ a' : (G.term r).Idx, (G.d r a' a) • (Rr.1 s a' * F.d s)) →
      ∃ Rnext : Row (r + 1),
        (∀ a, F.d r * Rnext.1 0 a = ∑ a', (G.d r a' a) • Rr.1 0 a') ∧
        (∀ s a,
          F.d (r + s + 1) * F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) (Rnext.1 (s + 1) a) =
            (∑ a', (G.d r a' a) • F.castRows (show r + (s + 1) = r + s + 1 by omega) (Rr.1 (s + 1) a')) +
            ((-1 : Poly k n) ^ (r + 1)) •
              (F.castRows (show r + 1 + s = r + s + 1 by omega) (Rnext.1 s a) * F.d s)) := by
    intro r Rr hzero hterm1
    have buildCol : ∀ (a : (G.term (r + 1)).Idx),
        ∃ col : ∀ s, Matrix (F.term (r + 1 + s)).Idx (F.term s).Idx (Poly k n),
          (∀ s, IsHomogMat (F.term s) (F.term (r + 1 + s)) ((G.term (r + 1)).shift a) (col s)) ∧
          (F.d r * col 0 = ∑ a', (G.d r a' a) • Rr.1 0 a') ∧
          (∀ s,
            F.d (r + s + 1) * F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) (col (s + 1)) =
              (∑ a', (G.d r a' a) • F.castRows (show r + (s + 1) = r + s + 1 by omega) (Rr.1 (s + 1) a')) +
              ((-1 : Poly k n) ^ (r + 1)) •
                (F.castRows (show r + 1 + s = r + s + 1 by omega) (col s) * F.d s)) := by
      intro a
      let StepS (s : ℕ) :=
        { U : Matrix (F.term (r + 1 + s)).Idx (F.term s).Idx (Poly k n) //
          IsHomogMat (F.term s) (F.term (r + 1 + s)) ((G.term (r + 1)).shift a) U ∧
          (match s with
          | 0 => F.d r * U = ∑ x : (G.term r).Idx, (G.d r x a) • Rr.1 0 x
          | _ + 1 => True) ∧
          F.d (r + s) * F.castRows (show r + 1 + s = r + s + 1 by omega) U * F.d s =
            ∑ x : (G.term r).Idx, (G.d r x a) • (Rr.1 s x * F.d s) }
      have stepS0 : StepS 0 := by
        let U0 := Classical.choose (hzero a)
        have hU0 := Classical.choose_spec (hzero a)
        refine ⟨U0, hU0.1, hU0.2, ?_⟩
        change F.d r * U0 * F.d 0 = _
        rw [hU0.2, Matrix.sum_mul]
        simp_rw [Matrix.smul_mul]
      have advanceS : ∀ (s : ℕ) (prev : StepS s),
          { next : StepS (s + 1) //
            F.d (r + s + 1) * F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) next.1 =
              (∑ a', (G.d r a' a) • F.castRows (show r + (s + 1) = r + s + 1 by omega) (Rr.1 (s + 1) a')) +
              ((-1 : Poly k n) ^ (r + 1)) •
                (F.castRows (show r + 1 + s = r + s + 1 by omega) prev.1 * F.d s) } := by
        intro s prev
        let T : Matrix (F.term (r + s + 1)).Idx (F.term (s + 1)).Idx (Poly k n) :=
          (∑ a', (G.d r a' a) • F.castRows (show r + (s + 1) = r + s + 1 by omega) (Rr.1 (s + 1) a')) +
          ((-1 : Poly k n) ^ (r + 1)) •
            (F.castRows (show r + 1 + s = r + s + 1 by omega) prev.1 * F.d s)
        have hT_hom : IsHomogMat (F.term (s + 1)) (F.term (r + s + 1)) ((G.term (r + 1)).shift a) T := by
          intro c b
          apply polyHomogInt_add
          · exact (isHomogMat_sum Finset.univ
              (fun a' => (G.d r a' a) • F.castRows (show r + (s + 1) = r + s + 1 by omega) (Rr.1 (s + 1) a'))
              (fun a' _ => by
                have h1 := G.d_homog r a' a; simp only [add_zero] at h1
                have h2 := F.castRows_homog (show r + (s + 1) = r + s + 1 by omega) (Rr.2 (s + 1) a')
                have h3 := isHomogMat_smul h1 h2
                have hdeg : (G.term (r + 1)).shift a - (G.term r).shift a' + (G.term r).shift a' =
                    (G.term (r + 1)).shift a := by ring
                rw [hdeg] at h3; exact h3)) c b
          · have hsign : PolyHomogInt ((-1 : Poly k n) ^ (r + 1)) 0 := by
              have : ((-1 : Poly k n) ^ (r + 1)) = MvPolynomial.C ((-1 : k) ^ (r + 1)) := by
                simp [map_pow]
              rw [this]; exact polyHomogInt_C _
            have hprev_cast := F.castRows_homog (show r + 1 + s = r + s + 1 by omega) prev.2.1
            have hprod := isHomogMat_mul hprev_cast (F.d_homog s)
            simp only [add_zero] at hprod
            have h4 := isHomogMat_smul hsign hprod
            simpa using h4 c b
        have hT_cyc : F.d (r + s) * T = 0 := by
          rw [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc]
          have h1 : ∑ x : (G.term r).Idx, F.d (r + s) * ((G.d r x a) •
              F.castRows (show r + (s + 1) = r + s + 1 by omega) (Rr.1 (s + 1) x)) =
              ((-1 : Poly k n) ^ r) • ∑ x : (G.term r).Idx, (G.d r x a) • (Rr.1 s x * F.d s) := by
            simp_rw [Matrix.mul_smul]
            exact hterm1 s a
          rw [h1, prev.2.2.2]
          have hpow : (-1 : Poly k n) ^ (r + 1) = -((-1 : Poly k n) ^ r) := by
            rw [pow_succ]; ring
          rw [hpow, neg_smul, add_neg_cancel]
        have hex := liftMatPos (r + s) (s + 1) ((G.term (r + 1)).shift a) T hT_hom hT_cyc
        let Uraw := Classical.choose hex
        have hUraw := Classical.choose_spec hex
        let U : Matrix (F.term (r + 1 + (s + 1))).Idx (F.term (s + 1)).Idx (Poly k n) :=
          F.castRows (show r + s + 2 = r + 1 + (s + 1) by omega) Uraw
        have hU_leib :
            F.d (r + s + 1) * F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) U = T := by
          dsimp only [U]
          rw [GradedFreeComplex.castRows_castRows, GradedFreeComplex.castRows_rfl]
          exact hUraw.2
        have hU_mul :
            F.d (r + (s + 1)) * F.castRows (show r + 1 + (s + 1) = r + (s + 1) + 1 by omega) U *
              F.d (s + 1) =
            ∑ x : (G.term r).Idx, (G.d r x a) • (Rr.1 (s + 1) x * F.d (s + 1)) := by
          have hmul_raw :
              (F.d (r + s + 1) * F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) U) *
                F.d (s + 1) =
              ∑ x : (G.term r).Idx, (G.d r x a) •
                (F.castRows (show r + (s + 1) = r + s + 1 by omega) (Rr.1 (s + 1) x) *
                  F.d (s + 1)) := by
            rw [hU_leib]
            dsimp only [T]
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, F.d_sq s,
              Matrix.mul_zero, smul_zero, add_zero, Matrix.sum_mul]
            simp_rw [Matrix.smul_mul]
          have hstep := congrArg (F.castRows (show r + s + 1 = r + (s + 1) by omega)) hmul_raw
          rw [F.castRows_mul, ← F.d_mul_castRows (show r + s + 1 = r + (s + 1) by omega)
            (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) U, F.castRows_sum] at hstep
          simp_rw [F.castRows_smul, F.castRows_mul, GradedFreeComplex.castRows_castRows,
            GradedFreeComplex.castRows_rfl] at hstep
          exact hstep
        exact ⟨⟨U, F.castRows_homog (show r + s + 2 = r + 1 + (s + 1) by omega) hUraw.1,
          trivial, hU_mul⟩, hU_leib⟩
      let colSt : (s : ℕ) → StepS s := Nat.rec stepS0 (fun s prev => (advanceS s prev).1)
      exact ⟨fun s => (colSt s).1, fun s => (colSt s).2.1,
        (colSt 0).2.2.1,
        fun s => (advanceS s (colSt s)).2⟩
    choose col hcol_hom hcol0 hcolS using buildCol
    exact ⟨⟨fun s a => col a s, fun s a => hcol_hom a s⟩, hcol0, fun s a => hcolS a s⟩
  -- Build the state tower `(r : ℕ) → State r` using `Nat.rec`
  let State (r : ℕ) :=
    { Rr : Row r //
      (∀ (h0 : r = 0) (s : ℕ) (u : (G.term r).Idx),
        Rr.1 s u = F.castRows (show s = r + s by omega)
          (1 : Matrix (F.term s).Idx (F.term s).Idx (Poly k n))) ∧
      (∀ a : (G.term (r + 1)).Idx,
        ∃ U : Matrix (F.term (r + 1)).Idx (F.term 0).Idx (Poly k n),
          IsHomogMat (F.term 0) (F.term (r + 1)) ((G.term (r + 1)).shift a) U ∧
          F.d r * U = ∑ a', (G.d r a' a) • Rr.1 0 a') ∧
      (∀ s (a : (G.term (r + 1)).Idx),
        ∑ a' : (G.term r).Idx, (G.d r a' a) •
          (F.d (r + s) * F.castRows (show r + (s + 1) = r + s + 1 by omega) (Rr.1 (s + 1) a')) =
          ((-1 : Poly k n) ^ r) • ∑ a' : (G.term r).Idx, (G.d r a' a) • (Rr.1 s a' * F.d s)) }
  have state0 : State 0 := by
    refine ⟨row0, fun _ _ _ => rfl, liftDeg1Zero, ?_⟩
    intro s a
    simp only [pow_zero, one_smul]
    apply Finset.sum_congr rfl
    intro a' _
    congr 1
    change F.d (0 + s) *
        F.castRows (show 0 + (s + 1) = 0 + s + 1 by omega)
          (F.castRows (Nat.zero_add (s + 1)).symm
            (1 : Matrix (F.term (s + 1)).Idx (F.term (s + 1)).Idx (Poly k n))) =
      F.castRows (Nat.zero_add s).symm
        (1 : Matrix (F.term s).Idx (F.term s).Idx (Poly k n)) * F.d s
    rw [GradedFreeComplex.castRows_castRows]
    have hL : F.d (0 + s) * F.castRows (show s + 1 = 0 + s + 1 by omega)
        (1 : Matrix (F.term (s + 1)).Idx (F.term (s + 1)).Idx (Poly k n)) =
        F.castRows (Nat.zero_add s).symm (F.d s) := by
      have := F.d_mul_castRows (Nat.zero_add s).symm rfl
        (1 : Matrix (F.term (s + 1)).Idx (F.term (s + 1)).Idx (Poly k n))
      simpa using this
    have hR : F.castRows (Nat.zero_add s).symm
        (1 : Matrix (F.term s).Idx (F.term s).Idx (Poly k n)) * F.d s =
        F.castRows (Nat.zero_add s).symm (F.d s) := by
      rw [← F.castRows_mul, Matrix.one_mul]
    rw [hL, hR]
  have advance : ∀ (r : ℕ) (st : State r),
      { st' : State (r + 1) //
        (∀ a, F.d r * st'.1.1 0 a = ∑ a', (G.d r a' a) • st.1.1 0 a') ∧
        (∀ s a,
          F.d (r + s + 1) * F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) (st'.1.1 (s + 1) a) =
            (∑ a', (G.d r a' a) • F.castRows (show r + (s + 1) = r + s + 1 by omega) (st.1.1 (s + 1) a')) +
            ((-1 : Poly k n) ^ (r + 1)) •
              (F.castRows (show r + 1 + s = r + s + 1 by omega) (st'.1.1 s a) * F.d s)) } := by
    intro r st
    have hex := buildNext r st.1 st.2.2.1 st.2.2.2
    let Rnext := Classical.choose hex
    have hRnext := Classical.choose_spec hex
    have hnext_zero : ∀ a : (G.term (r + 2)).Idx,
        ∃ U : Matrix (F.term (r + 2)).Idx (F.term 0).Idx (Poly k n),
          IsHomogMat (F.term 0) (F.term (r + 2)) ((G.term (r + 2)).shift a) U ∧
          F.d (r + 1) * U = ∑ a', (G.d (r + 1) a' a) • Rnext.1 0 a' := by
      intro a
      apply liftMatPos r 0 ((G.term (r + 2)).shift a)
      · exact isHomogMat_sum Finset.univ (fun a' => (G.d (r + 1) a' a) • Rnext.1 0 a')
          (fun a' _ => by
            have h1 := G.d_homog (r + 1) a' a; simp only [add_zero] at h1
            have h2 := Rnext.2 0 a'
            have h3 := isHomogMat_smul h1 h2
            have hdeg : (G.term (r + 2)).shift a - (G.term (r + 1)).shift a' + (G.term (r + 1)).shift a' =
                (G.term (r + 2)).shift a := by ring
            rw [hdeg] at h3; exact h3)
      · rw [Matrix.mul_sum]
        have hstep : ∑ x : (G.term (r + 1)).Idx, F.d r * ((G.d (r + 1) x a) • Rnext.1 0 x) =
            ∑ x : (G.term (r + 1)).Idx, ∑ a'' : (G.term r).Idx,
              (G.d (r + 1) x a * G.d r a'' x) • st.1.1 0 a'' := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Matrix.mul_smul, hRnext.1 x, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro a'' _
          rw [smul_smul]
        rw [hstep, Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro a'' _
        rw [← Finset.sum_smul]
        have hsq : (G.d r * G.d (r + 1)) a'' a = 0 := by rw [G.d_sq r]; rfl
        rw [Matrix.mul_apply] at hsq
        have hcomm : ∑ a', G.d (r + 1) a' a * G.d r a'' a' = 0 :=
          (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hsq
        rw [hcomm, zero_smul]
    have hnext_term1 : ∀ s (a : (G.term (r + 2)).Idx),
        ∑ a' : (G.term (r + 1)).Idx, (G.d (r + 1) a' a) •
          (F.d (r + 1 + s) * F.castRows (show r + 1 + (s + 1) = r + 1 + s + 1 by omega)
            (Rnext.1 (s + 1) a')) =
        ((-1 : Poly k n) ^ (r + 1)) •
          ∑ a' : (G.term (r + 1)).Idx, (G.d (r + 1) a' a) • (Rnext.1 s a' * F.d s) := by
      intro s a
      have hterm : ∀ a' : (G.term (r + 1)).Idx,
          F.d (r + 1 + s) * F.castRows (show r + 1 + (s + 1) = r + 1 + s + 1 by omega)
            (Rnext.1 (s + 1) a') =
          (∑ a'' : (G.term r).Idx, (G.d r a'' a') •
            F.castRows (show r + (s + 1) = r + 1 + s by omega) (st.1.1 (s + 1) a'')) +
          ((-1 : Poly k n) ^ (r + 1)) • (Rnext.1 s a' * F.d s) := by
        intro a'
        have h := congrArg (F.castRows (show r + s + 1 = r + 1 + s by omega)) (hRnext.2 s a')
        rw [← F.d_mul_castRows (show r + s + 1 = r + 1 + s by omega)
          (show r + 1 + (s + 1) = r + s + 1 + 1 by omega) (Rnext.1 (s + 1) a')] at h
        rw [F.castRows_add, F.castRows_sum, F.castRows_smul, F.castRows_mul,
          GradedFreeComplex.castRows_castRows, GradedFreeComplex.castRows_rfl] at h
        simp_rw [F.castRows_smul, GradedFreeComplex.castRows_castRows] at h
        exact h
      simp_rw [hterm, smul_add, Finset.sum_add_distrib]
      have hkill : ∑ a' : (G.term (r + 1)).Idx, (G.d (r + 1) a' a) •
          ∑ a'' : (G.term r).Idx, (G.d r a'' a') •
            F.castRows (show r + (s + 1) = r + 1 + s by omega) (st.1.1 (s + 1) a'') = 0 := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro a'' _
        rw [← Finset.sum_smul]
        have hsq : (G.d r * G.d (r + 1)) a'' a = 0 := by rw [G.d_sq r]; rfl
        rw [Matrix.mul_apply] at hsq
        have hcomm : ∑ a', G.d (r + 1) a' a * G.d r a'' a' = 0 :=
          (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hsq
        rw [hcomm, zero_smul]
      rw [hkill, zero_add, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a' _
      rw [smul_comm]
    exact ⟨⟨Rnext, fun h => by omega, hnext_zero, hnext_term1⟩, hRnext.1, hRnext.2⟩
  let states : (r : ℕ) → State r := Nat.rec state0 (fun r st => (advance r st).1)
  exact ⟨fun r s a => (states r).1.1 s a, fun r s a => (states r).1.2 s a,
    fun s u => (states 0).2.1 rfl s u,
    fun r a => (advance r (states r)).2.1 a,
    fun r s a => (advance r (states r)).2.2 s a⟩

/-- Reversed dual complex `P_i = Hom_S(F_{p - i}, S)` for `i ≤ p`, and `0` for `i > p`. -/
def reversedDual (F : GradedFreeComplex k n) (p : ℕ) : GradedFreeComplex k n where
  term i :=
    { Idx := PLift (i ≤ p) × (F.term (p - i)).Idx
      shift := fun x => -(F.term (p - i)).shift x.2 }
  d i := Matrix.of fun r c =>
    if h : i + 1 ≤ p then
      (F.d (p - (i + 1))) c.2 (F.castIdx (show p - i = p - (i + 1) + 1 by omega) r.2)
    else
      0
  d_homog i := by
    intro r c
    change PolyHomogInt
      (if h : i + 1 ≤ p then
        (F.d (p - (i + 1))) c.2 (F.castIdx (show p - i = p - (i + 1) + 1 by omega) r.2)
      else 0)
      (-(F.term (p - (i + 1))).shift c.2 - (-(F.term (p - i)).shift r.2) + 0)
    split_ifs with h
    · have hhom := F.d_homog (p - (i + 1)) c.2
        (F.castIdx (show p - i = p - (i + 1) + 1 by omega) r.2)
      rw [F.shift_castIdx] at hhom
      have hdeg : -(F.term (p - (i + 1))).shift c.2 - -(F.term (p - i)).shift r.2 + 0 =
          (F.term (p - i)).shift r.2 - (F.term (p - (i + 1))).shift c.2 + 0 := by ring
      rw [hdeg]
      exact hhom
    · exact polyHomogInt_zero _
  d_sq i := by
    refine Matrix.ext fun r c => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    by_cases h2 : i + 2 ≤ p
    · have h1 : i + 1 ≤ p := by omega
      simp only [h1, h2, ↓reduceDIte]
      rw [Fintype.sum_prod_type]
      have hplift : (Finset.univ : Finset (PLift (i + 1 ≤ p))) = {⟨h1⟩} := by
        ext x; cases x; simp
      rw [hplift, Finset.sum_singleton]
      have hsub1 : p - i = p - (i + 1) + 1 := by omega
      have hsub2 : p - (i + 1) = p - (i + 2) + 1 := by omega
      have hsq : (F.d (p - (i + 2)) * F.d (p - (i + 2) + 1)) c.2
          (F.castIdx (show p - i = p - (i + 2) + 2 by omega) r.2) = 0 := by
        rw [F.d_sq (p - (i + 2))]; rfl
      rw [Matrix.mul_apply] at hsq
      rw [← hsq]
      trans ∑ x : (F.term (p - (i + 1))).Idx,
          F.d (p - (i + 2)) c.2 (F.castIdx hsub2 x) *
          F.d (p - (i + 1)) x (F.castIdx hsub1 r.2)
      · apply Finset.sum_congr rfl; intro x _; rw [mul_comm]
      · refine Fintype.sum_equiv
          { toFun := F.castIdx hsub2
            invFun := F.castIdx hsub2.symm
            left_inv := fun x => by simp
            right_inv := fun x => by simp } _ _ ?_
        intro x
        have hcast : ∀ (m : ℕ) (hm : m = p - (i + 1)) (a : (F.term m).Idx),
            F.d (p - (i + 2)) c.2 (F.castIdx (hm.trans hsub2) a) *
              F.d m a (F.castIdx (hsub1.trans (congrArg (· + 1) hm.symm)) r.2) =
            F.d (p - (i + 2)) c.2 (F.castIdx (hm.trans hsub2) a) *
              F.d (p - (i + 1)) (F.castIdx hm a) (F.castIdx hsub1 r.2) := by
          intro m hm a; subst hm; rfl
        have h0 := hcast (p - (i + 2) + 1) hsub2.symm (F.castIdx hsub2 x)
        simpa using h0.symm
    · apply Finset.sum_eq_zero
      intro x _
      simp only [h2, ↓reduceDIte, mul_zero]

lemma reversedDual_isMinimal (F : GradedFreeComplex k n) (hF : F.IsMinimal) (p : ℕ) :
    (reversedDual F p).IsMinimal := by
  intro i r c
  change MvPolynomial.constantCoeff
    (if h : i + 1 ≤ p then
      (F.d (p - (i + 1))) c.2 (F.castIdx (show p - i = p - (i + 1) + 1 by omega) r.2)
    else 0) = 0
  split_ifs with h
  · exact hF _ _ _
  · exact map_zero _

/-- Given a complex `F` of length `p`, a complex `G`, an action lift `μ` satisfying the graded
Leibniz identities, and a dual functional `φ : (F.term p).Idx → Poly k n` of internal degree `-d`,
build the homogeneous comparison chain map `η : G → reversedDual F p` of internal degree `-d`.
Stated for general `GradedFreeComplex` so it works identically over `k` and over any base-change
field `K` (used in both Theorem 1.1 and Corollary 3.1). -/
def comparisonChainMapOfComplex (F G : GradedFreeComplex k n)
    {p : ℕ} (hF_len : F.HasLength p)
    (μ : ∀ (r s : ℕ) (_a : (G.term r).Idx), Matrix (F.term (r + s)).Idx (F.term s).Idx (Poly k n))
    (hμ_hom : ∀ r s a, IsHomogMat (F.term s) (F.term (r + s)) ((G.term r).shift a) (μ r s a))
    (hμ_leib0 : ∀ r a, F.d r * μ (r + 1) 0 a = ∑ a', (G.d r a' a) • μ r 0 a')
    (hμ_leibS : ∀ r s a,
      F.d (r + s + 1) * F.castRows (show r + 1 + (s + 1) = r + s + 1 + 1 by omega)
          (μ (r + 1) (s + 1) a) =
        (∑ a', (G.d r a' a) •
          F.castRows (show r + (s + 1) = r + s + 1 by omega) (μ r (s + 1) a')) +
        ((-1 : Poly k n) ^ (r + 1)) •
          (F.castRows (show r + 1 + s = r + s + 1 by omega) (μ (r + 1) s a) * F.d s))
    (d : ℤ) (φ : (F.term p).Idx → Poly k n)
    (hφ_hom : ∀ c, PolyHomogInt (φ c) ((F.term p).shift c - d)) :
    GradedChainMap G (reversedDual F p) (-d) where
  f i := Matrix.of fun r a =>
    ((-1 : Poly k n) ^ (i * (i - 1) / 2)) *
      ∑ c : (F.term p).Idx, φ c *
        (μ i (p - i) a) (F.castIdx (show p = i + (p - i) by have := r.1.down; omega) c) r.2
  f_homog i := by
    intro r a
    have hi : i ≤ p := r.1.down
    change PolyHomogInt
      (((-1 : Poly k n) ^ (i * (i - 1) / 2)) *
        ∑ c : (F.term p).Idx, φ c *
          (μ i (p - i) a) (F.castIdx (show p = i + (p - i) by omega) c) r.2)
      ((G.term i).shift a - -(F.term (p - i)).shift r.2 + -d)
    have hsign : PolyHomogInt ((-1 : Poly k n) ^ (i * (i - 1) / 2)) 0 := by
      have : ((-1 : Poly k n) ^ (i * (i - 1) / 2)) = MvPolynomial.C ((-1 : k) ^ (i * (i - 1) / 2)) := by
        simp [map_pow]
      rw [this]; exact polyHomogInt_C _
    have hsum : PolyHomogInt
        (∑ c : (F.term p).Idx, φ c *
          (μ i (p - i) a) (F.castIdx (show p = i + (p - i) by omega) c) r.2)
        ((G.term i).shift a - (-(F.term (p - i)).shift r.2) + (-d)) := by
      apply polyHomogInt_sum
      intro c _
      have h1 := hφ_hom c
      have h2 := hμ_hom i (p - i) a (F.castIdx (show p = i + (p - i) by omega) c) r.2
      rw [F.shift_castIdx] at h2
      have hdeg : (G.term i).shift a - -(F.term (p - i)).shift r.2 + -d =
          ((F.term p).shift c - d) +
          ((F.term (p - i)).shift r.2 - (F.term p).shift c + (G.term i).shift a) := by ring
      rw [hdeg]
      exact polyHomogInt_mul h1 h2
    have hdeg0 : (G.term i).shift a - -(F.term (p - i)).shift r.2 + -d =
        0 + ((G.term i).shift a - -(F.term (p - i)).shift r.2 + -d) := by ring
    rw [hdeg0]
    exact polyHomogInt_mul hsign hsum
  comm i := by
    refine Matrix.ext fun r a => ?_
    have hi : i ≤ p := r.1.down
    have hF_empty : IsEmpty (F.term (p + 1)).Idx :=
      Fintype.card_eq_zero_iff.mp (hF_len.2 (p + 1) (by omega))
    by_cases hlt : i + 1 ≤ p
    · have hsub : p - (i + 1) + 1 = p - i := by omega
      have hsum_idx : i + (p - (i + 1)) + 1 = p := by omega
      have hleib := hμ_leibS i (p - (i + 1)) a
      have hL0 : F.d (i + (p - (i + 1)) + 1) *
          F.castRows (show i + 1 + (p - (i + 1) + 1) = i + (p - (i + 1)) + 1 + 1 by omega)
            (μ (i + 1) (p - (i + 1) + 1) a) = 0 := by
        refine Matrix.ext fun x y => ?_
        simp only [Matrix.mul_apply, Matrix.zero_apply]
        have hemp' : IsEmpty (F.term (i + (p - (i + 1)) + 1 + 1)).Idx := by
          rw [hsum_idx]; exact hF_empty
        exact Finset.sum_eq_zero fun z _ => (hemp'.false z).elim
      rw [hL0] at hleib
      rw [Matrix.mul_apply, Matrix.mul_apply]
      change ∑ j : PLift (i + 1 ≤ p) × (F.term (p - (i + 1))).Idx,
          (if h : i + 1 ≤ p then F.d (p - (i + 1)) j.2 (F.castIdx (show p - i = p - (i + 1) + 1 by omega) r.2) else 0) *
          ((-1 : Poly k n) ^ ((i + 1) * (i + 1 - 1) / 2) *
            ∑ c : (F.term p).Idx, φ c *
              μ (i + 1) (p - (i + 1)) a (F.castIdx (show p = i + 1 + (p - (i + 1)) by have := j.1.down; omega) c) j.2) =
        ∑ a' : (G.term i).Idx,
          ((-1 : Poly k n) ^ (i * (i - 1) / 2) *
            ∑ c : (F.term p).Idx, φ c *
              μ i (p - i) a' (F.castIdx (show p = i + (p - i) by omega) c) r.2) *
          G.d i a' a
      simp only [hlt, ↓reduceDIte]
      rw [Fintype.sum_prod_type]
      have hplift : (Finset.univ : Finset (PLift (i + 1 ≤ p))) = {⟨hlt⟩} := by
        ext x; cases x; simp
      rw [hplift, Finset.sum_singleton]
      have hLHS : ∑ b' : (F.term (p - (i + 1))).Idx,
          F.d (p - (i + 1)) b' (F.castIdx hsub.symm r.2) *
          ((-1 : Poly k n) ^ ((i + 1) * (i + 1 - 1) / 2) *
            ∑ c : (F.term p).Idx, φ c *
              μ (i + 1) (p - (i + 1)) a
                (F.castIdx (show p = i + 1 + (p - (i + 1)) by omega) c) b') =
          ((-1 : Poly k n) ^ ((i + 1) * i / 2)) *
            ∑ c : (F.term p).Idx, φ c *
              (F.castRows (show i + 1 + (p - (i + 1)) = i + (p - (i + 1)) + 1 by omega)
                (μ (i + 1) (p - (i + 1)) a) * F.d (p - (i + 1)))
                (F.castIdx hsum_idx.symm c) (F.castIdx hsub.symm r.2) := by
        simp only [Nat.add_sub_cancel, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro b' _
        rw [F.castRows_apply, F.castIdx_castIdx]
        ring
      have hRHS : ∑ a' : (G.term i).Idx,
          ((-1 : Poly k n) ^ (i * (i - 1) / 2) *
            ∑ c : (F.term p).Idx, φ c *
              μ i (p - i) a' (F.castIdx (show p = i + (p - i) by omega) c) r.2) *
          G.d i a' a =
          ((-1 : Poly k n) ^ (i * (i - 1) / 2)) *
            ∑ c : (F.term p).Idx, φ c *
              (∑ a' : (G.term i).Idx, (G.d i a' a) •
                F.castRows (show i + (p - (i + 1) + 1) = i + (p - (i + 1)) + 1 by omega)
                  (μ i (p - (i + 1) + 1) a'))
                (F.castIdx hsum_idx.symm c) (F.castIdx hsub.symm r.2) := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro a' _
        rw [F.castRows_apply, F.castIdx_castIdx]
        have hmu_eq : ∀ (m : ℕ) (hm : m = p - i),
            μ i m a' (F.castIdx (show p = i + m by omega) c) (F.castIdx hm.symm r.2) =
              μ i (p - i) a' (F.castIdx (show p = i + (p - i) by omega) c) r.2 := by
          intro m hm; subst hm; rfl
        rw [hmu_eq (p - (i + 1) + 1) hsub]
        ring
      rw [hLHS, hRHS]
      have hrel : ∀ c : (F.term p).Idx,
          (∑ a' : (G.term i).Idx, (G.d i a' a) •
            F.castRows (show i + (p - (i + 1) + 1) = i + (p - (i + 1)) + 1 by omega)
              (μ i (p - (i + 1) + 1) a'))
            (F.castIdx hsum_idx.symm c) (F.castIdx hsub.symm r.2) =
          ((-1 : Poly k n) ^ i) *
            (F.castRows (show i + 1 + (p - (i + 1)) = i + (p - (i + 1)) + 1 by omega)
              (μ (i + 1) (p - (i + 1)) a) * F.d (p - (i + 1)))
              (F.castIdx hsum_idx.symm c) (F.castIdx hsub.symm r.2) := by
        intro c
        have hc : (0 : Matrix (F.term (i + (p - (i + 1)) + 1)).Idx (F.term (p - (i + 1) + 1)).Idx (Poly k n))
            (F.castIdx hsum_idx.symm c) (F.castIdx hsub.symm r.2) =
            ((∑ a' : (G.term i).Idx, (G.d i a' a) •
              F.castRows (show i + (p - (i + 1) + 1) = i + (p - (i + 1)) + 1 by omega)
                (μ i (p - (i + 1) + 1) a')) +
            ((-1 : Poly k n) ^ (i + 1)) •
              (F.castRows (show i + 1 + (p - (i + 1)) = i + (p - (i + 1)) + 1 by omega)
                (μ (i + 1) (p - (i + 1)) a) * F.d (p - (i + 1))))
            (F.castIdx hsum_idx.symm c) (F.castIdx hsub.symm r.2) := by
          rw [← hleib]
        simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hc
        have hneg : (-1 : Poly k n) ^ (i + 1) = -((-1 : Poly k n) ^ i) := by
          rw [pow_succ]; ring
        rw [hneg] at hc
        linear_combination hc.symm
      simp_rw [hrel]
      have hsign_step : (i + 1) * i / 2 = i * (i - 1) / 2 + i := by
        cases i with
        | zero => simp
        | succ m =>
          have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      rw [hsign_step, pow_add, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    · have hip : i = p := by omega
      subst i
      rw [Matrix.mul_apply, Matrix.mul_apply]
      change ∑ j : PLift (p + 1 ≤ p) × (F.term (p - (p + 1))).Idx,
          (if h : p + 1 ≤ p then
            F.d (p - (p + 1)) j.2 (F.castIdx (show p - p = p - (p + 1) + 1 by omega) r.2)
          else 0) *
          ((-1 : Poly k n) ^ ((p + 1) * (p + 1 - 1) / 2) *
            ∑ c : (F.term p).Idx, φ c *
              μ (p + 1) (p - (p + 1)) a (F.castIdx (show p = p + 1 + (p - (p + 1)) by have := j.1.down; omega) c) j.2) =
        ∑ a' : (G.term p).Idx,
          ((-1 : Poly k n) ^ (p * (p - 1) / 2) *
            ∑ c : (F.term p).Idx, φ c *
              μ p (p - p) a' (F.castIdx (show p = p + (p - p) by omega) c) r.2) *
          G.d p a' a
      simp only [hlt, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      symm
      have hL0 : F.d p * μ (p + 1) 0 a = 0 := by
        refine Matrix.ext fun x y => ?_
        simp only [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun z _ => (hF_empty.false z).elim
      have hleib0 := hμ_leib0 p a
      rw [hL0] at hleib0
      trans ((-1 : Poly k n) ^ (p * (p - 1) / 2)) *
        ∑ c : (F.term p).Idx, φ c *
          (∑ a' : (G.term p).Idx, (G.d p a' a) • μ p 0 a')
            (F.castIdx (Nat.add_zero p).symm c) (F.castIdx (Nat.sub_self p) r.2)
      · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro a' _
        have hcr : ∀ (m : ℕ) (hm : m = 0) (y : (F.term m).Idx),
            μ p m a' (F.castIdx (show p = p + m by omega) c) y =
              μ p 0 a' (F.castIdx (Nat.add_zero p).symm c) (F.castIdx hm y) := by
          intro m hm y; subst hm; rfl
        rw [hcr (p - p) (Nat.sub_self p) r.2]
        ring
      · rw [← hleib0]
        simp

/-- **Theorem 1.1 (`last`):**
Let `M ≠ 0` be a graded `S`-module with minimal graded free resolution `F` of length `p`,
and let `J ≤ Module.annihilator S M` be a homogeneous ideal with graded free resolution `G`
of `S / J` (`G₀ = S(-0)`).
For `q = 0`, `T_p(M) ≤ T_p(M) + T_0(S/J)` holds unconditionally.
For `q ≥ 1` admitting a linear `q`-plane section `HasLinearSection k n J q`, we have BOTH
`q ≤ p` and `T_p(M) ≤ T_{p - q}(M) + T_q(S / J)` (in `WithBot ℤ`). -/
theorem theorem_last {M : Type*} [AddCommGroup M] [Module (Poly k n) M]
    {J : Ideal (Poly k n)} (hJ : J ≤ Module.annihilator (Poly k n) M)
    (F : GradedFreeResolution (k := k) (n := n) M) (hF_min : F.IsMinimal)
    {p : ℕ} (hF_len : F.HasLength p)
    (G : IdealFreeRes k n J)
    (q : ℕ) (hsec : q = 0 ∨ HasLinearSection k n J q) :
    q ≤ p ∧ F.maxShiftAt p ≤ F.maxShiftAt (p - q) + G.maxShiftAt q := by
  rcases hsec with rfl | hsec'
  · refine ⟨Nat.zero_le p, ?_⟩
    have hG0 : G.maxShiftAt 0 = (0 : WithBot ℤ) := by
      unfold GradedFreeComplex.maxShiftAt
      rw [G.term_zero]
      exact GradedFreeMod.maxShift_single 0
    rw [Nat.sub_zero, hG0, add_zero]
  · obtain ⟨sec⟩ := hsec'
    by_cases hq0 : q = 0
    · subst hq0
      refine ⟨Nat.zero_le p, ?_⟩
      have hG0 : G.maxShiftAt 0 = (0 : WithBot ℤ) := by
        unfold GradedFreeComplex.maxShiftAt
        rw [G.term_zero]
        exact GradedFreeMod.maxShift_single 0
      rw [Nat.sub_zero, hG0, add_zero]
    · have hq1 : 1 ≤ q := by omega
      obtain ⟨c₀, hc₀⟩ := (F.term p).exists_maxShift_of_rank_pos hF_len.1
      set d : ℤ := (F.term p).shift c₀
      obtain ⟨μ, hμ_hom, hμ0, hμ_leib0, hμ_leibS⟩ := exists_action_lift hJ F G
      let φ : (F.term p).Idx → Poly k n := Pi.single c₀ 1
      have hφ_hom : ∀ c, PolyHomogInt (φ c) ((F.term p).shift c - d) := by
        intro c
        simp only [φ, Pi.single_apply]
        split_ifs with h
        · subst h; rw [sub_self]; exact polyHomogInt_one
        · exact polyHomogInt_zero _
      let η := comparisonChainMapOfComplex F.toGradedFreeComplex G.toGradedFreeComplex
        hF_len μ hμ_hom hμ_leib0 hμ_leibS d φ hφ_hom
      have hη0 : ∃ b₀ : ((reversedDual F.toGradedFreeComplex p).term 0).Idx,
          MvPolynomial.constantCoeff
            (η.f 0 b₀ (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ())) ≠ 0 := by
        refine ⟨(⟨Nat.zero_le p⟩, c₀), ?_⟩
        have hval : η.f 0 (⟨Nat.zero_le p⟩, c₀)
            (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()) = 1 := by
          change ((-1 : Poly k n) ^ (0 * (0 - 1) / 2)) *
              ∑ c : (F.term p).Idx, φ c *
                (μ 0 (p - 0) (cast (congrArg GradedFreeMod.Idx G.term_zero.symm) ()))
                  (F.castIdx (show p = 0 + (p - 0) by omega) c) c₀ = 1
          rw [zero_mul, Nat.zero_div, pow_zero, one_mul]
          rw [hμ0 (p - 0) _]
          have hterm : ∀ c : (F.term p).Idx,
              φ c * (F.castRows (Nat.zero_add (p - 0)).symm
                (1 : Matrix (F.term (p - 0)).Idx (F.term (p - 0)).Idx (Poly k n)))
                (F.castIdx (show p = 0 + (p - 0) by omega) c) c₀ =
              if c = c₀ then 1 else 0 := by
            intro c
            rw [F.castRows_apply, F.castIdx_castIdx]
            simp only [φ, Pi.single_apply]
            split_ifs with h
            · subst h; rw [one_mul]; exact Matrix.one_apply_eq _
            · rw [zero_mul]
          simp [hterm]
        rw [hval, map_one]
        exact one_ne_zero
      have hne_mod := lemma_detect hq1 G (reversedDual F.toGradedFreeComplex p)
        (reversedDual_isMinimal F.toGradedFreeComplex hF_min p) η hη0 sec
      have hne : η.f q ≠ 0 := by
        intro h0
        apply hne_mod
        rw [h0, Matrix.map_zero _ (map_zero _)]
      have hex : ∃ (r : ((reversedDual F.toGradedFreeComplex p).term q).Idx) (a : (G.term q).Idx),
          η.f q r a ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        exact Matrix.ext fun r a => hall r a
      obtain ⟨r, a, hra⟩ := hex
      have hqp : q ≤ p := r.1.down
      refine ⟨hqp, ?_⟩
      have hhom := η.f_homog q r a
      have hnn : 0 ≤ (G.term q).shift a - (-(F.term (p - q)).shift r.2) + (-d) :=
        polyHomogInt_nonneg_of_ne_zero hhom hra
      have hd_le : d ≤ (F.term (p - q)).shift r.2 + (G.term q).shift a := by omega
      change (F.term p).maxShift ≤ (F.term (p - q)).maxShift + (G.term q).maxShift
      rw [hc₀]
      calc ((d : ℤ) : WithBot ℤ)
          ≤ (((F.term (p - q)).shift r.2 + (G.term q).shift a : ℤ) : WithBot ℤ) :=
            WithBot.coe_le_coe.mpr hd_le
        _ = ((F.term (p - q)).shift r.2 : WithBot ℤ) + ((G.term q).shift a : WithBot ℤ) := by
            rw [WithBot.coe_add]
        _ ≤ (F.term (p - q)).maxShift + (G.term q).maxShift :=
            add_le_add ((F.term (p - q)).le_maxShift r.2) ((G.term q).le_maxShift a)

end ActionLiftAndDual

end McCulloughShift
