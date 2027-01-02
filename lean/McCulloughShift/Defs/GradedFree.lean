-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Core Definitions for Graded Free Resolutions and Maximal Graded Shifts

This file defines all shared objects used in the statements and proofs for
McCullough's conjecture on the last maximal graded shift:
- Standard graded polynomial ring `Poly k n = MvPolynomial (Fin n) k`,
- Homogeneous maximal ideal `homMaxIdeal k n`,
- Finite graded free `Poly k n`-modules (`GradedFreeMod`), graded Betti multiplicities
  (`shiftMult`), and maximal graded shifts (`maxShift` in `WithBot ℤ`, with `⊥` representing `-∞`),
- Homogeneous matrices of integer internal degree (`PolyHomogInt`, `IsHomogMat`) and minimal
  matrices (`IsMinimalMat`),
- Graded free complexes (`GradedFreeComplex`), positive-degree exactness (`ExactPos`),
  minimality (`IsMinimal`), resolution length (`HasLength`), resolutions of cyclic quotients
  `S/J` (`IdealFreeRes`) and general `S`-modules `M` (`GradedFreeResolution`),
- Homogeneous chain maps (`GradedChainMap`),
- Linear `q`-plane sections (`LinearSectionData`, `HasLinearSection`),
- Graded pieces `quotGradedPiece` of `R / (y₁, ..., y_q)` for the degreewise Betti bound.
-/

@[expose] public section
noncomputable section

namespace McCulloughShift

/-- Standard graded polynomial ring `S = k[x₁, ..., xₙ]`. -/
abbrev Poly (k : Type*) [CommSemiring k] (n : ℕ) := MvPolynomial (Fin n) k

/-- The homogeneous maximal ideal `𝔪 = (x₁, ..., xₙ)` of `k[x₁, ..., xₙ]`, defined as the kernel
of `MvPolynomial.constantCoeff`. -/
def homMaxIdeal (k : Type*) [CommRing k] (n : ℕ) : Ideal (Poly k n) :=
  RingHom.ker (MvPolynomial.constantCoeff (σ := Fin n) (R := k))

/-- Predicate that a polynomial is homogeneous of integer degree `m`:
zero if `m < 0`, and `MvPolynomial.IsHomogeneous f m.toNat` if `0 ≤ m`. -/
def PolyHomogInt {k : Type*} [CommSemiring k] {n : ℕ} (f : Poly k n) (m : ℤ) : Prop :=
  if 0 ≤ m then f.IsHomogeneous m.toNat else f = 0

/-- A finite graded free `S`-module `⨁_{a ∈ Idx} S(-shift a)`. -/
structure GradedFreeMod (k : Type*) [Field k] (n : ℕ) where
  Idx : Type
  [fintype : Fintype Idx]
  [decEq : DecidableEq Idx]
  shift : Idx → ℤ

attribute [instance] GradedFreeMod.fintype GradedFreeMod.decEq

namespace GradedFreeMod

variable {k : Type*} [Field k] {n : ℕ}

/-- The zero graded free module. -/
def zero : GradedFreeMod k n where
  Idx := Empty
  shift := Empty.elim

/-- The rank-1 graded free module `S(-d)` with generator in degree `d`. -/
def single (d : ℤ) : GradedFreeMod k n where
  Idx := Unit
  shift := fun _ => d

/-- Rank (number of free generators) of a graded free module. -/
def rank (V : GradedFreeMod k n) : ℕ := Fintype.card V.Idx

/-- Number of summands `S(-d)` in `V`. -/
def shiftMult (V : GradedFreeMod k n) (d : ℤ) : ℕ :=
  (Finset.univ.filter fun a : V.Idx => V.shift a = d).card

/-- Maximal graded shift `max {d : shiftMult V d > 0}` in `WithBot ℤ` (`⊥` when `V` has rank `0`). -/
def maxShift (V : GradedFreeMod k n) : WithBot ℤ :=
  Finset.univ.sup fun a : V.Idx => (V.shift a : WithBot ℤ)

/-- Dual graded free module `Hom_S(V, S)`, where `S(-u)^* ≅ S(u) = S(-(-u))`. -/
def dual (V : GradedFreeMod k n) : GradedFreeMod k n where
  Idx := V.Idx
  shift := fun a => -V.shift a

/-- Degree shift `V(-d)`, replacing each shift `u` by `u + d`. -/
def shiftBy (V : GradedFreeMod k n) (d : ℤ) : GradedFreeMod k n where
  Idx := V.Idx
  shift := fun a => V.shift a + d

/-- Direct sum of two graded free modules. -/
def sum (V W : GradedFreeMod k n) : GradedFreeMod k n where
  Idx := V.Idx ⊕ W.Idx
  shift := Sum.elim V.shift W.shift

end GradedFreeMod

/-- A matrix `A : V → W` is homogeneous of internal degree `δ` if each entry `(b, a)` from
`S(-V.shift a)` to `S(-W.shift b)` is homogeneous of integer degree `V.shift a - W.shift b + δ`. -/
def IsHomogMat {k : Type*} [Field k] {n : ℕ}
    (V W : GradedFreeMod k n) (δ : ℤ) (A : Matrix W.Idx V.Idx (Poly k n)) : Prop :=
  ∀ b a, PolyHomogInt (A b a) (V.shift a - W.shift b + δ)

/-- A matrix over `S` is minimal if all entries lie in the homogeneous maximal ideal `𝔪`
(equivalently, have constant coefficient `0`). -/
def IsMinimalMat {k : Type*} [CommRing k] {n : ℕ} {I J : Type}
    (A : Matrix I J (Poly k n)) : Prop :=
  ∀ i j, MvPolynomial.constantCoeff (A i j) = 0

/-- A nonnegative homologically graded complex of finite graded free `S`-modules with degree-0
differentials `d i : term (i + 1) → term i`. -/
structure GradedFreeComplex (k : Type*) [Field k] (n : ℕ) where
  term : ℕ → GradedFreeMod k n
  d : ∀ i, Matrix (term i).Idx (term (i + 1)).Idx (Poly k n)
  d_homog : ∀ i, IsHomogMat (term (i + 1)) (term i) 0 (d i)
  d_sq : ∀ i, d i * d (i + 1) = 0

namespace GradedFreeComplex

variable {k : Type*} [Field k] {n : ℕ}

/-- Exactness in all positive homological degrees `i + 1 ≥ 1`. -/
def ExactPos (C : GradedFreeComplex k n) : Prop :=
  ∀ (i : ℕ) (v : (C.term (i + 1)).Idx → Poly k n),
    (C.d i).mulVec v = 0 →
      ∃ w : (C.term (i + 2)).Idx → Poly k n, (C.d (i + 1)).mulVec w = v

/-- Minimality: every differential matrix has entries in `𝔪`. -/
def IsMinimal (C : GradedFreeComplex k n) : Prop :=
  ∀ i, IsMinimalMat (C.d i)

/-- Length `p`: `term p` is nonzero (`rank > 0`) and `term i` is zero (`rank = 0`) for all `i > p`. -/
def HasLength (C : GradedFreeComplex k n) (p : ℕ) : Prop :=
  0 < (C.term p).rank ∧ ∀ i, p < i → (C.term i).rank = 0

/-- Graded Betti number `β_{i, d}` read from `C`. -/
def betti (C : GradedFreeComplex k n) (i : ℕ) (d : ℤ) : ℕ :=
  (C.term i).shiftMult d

/-- Maximal graded shift `T_i` in homological degree `i` (in `WithBot ℤ`, `⊥ = -∞`). -/
def maxShiftAt (C : GradedFreeComplex k n) (i : ℕ) : WithBot ℤ :=
  (C.term i).maxShift

end GradedFreeComplex

/-- A graded free resolution `G` of `S / J` with `G₀ = S(-0)` and the usual augmentation
`S → S / J` (so `im(d₀) = J` and `G` is exact in positive degrees). -/
structure IdealFreeRes (k : Type*) [Field k] (n : ℕ) (J : Ideal (Poly k n))
    extends GradedFreeComplex k n where
  term_zero : term 0 = GradedFreeMod.single 0
  exact_pos : toGradedFreeComplex.ExactPos
  image_d0 : ∀ f : Poly k n, f ∈ J ↔
    ∃ v : (term 1).Idx → Poly k n,
      (d 0).mulVec v (cast (congrArg GradedFreeMod.Idx term_zero.symm) ()) = f

/-- A graded free resolution `F` of an `S`-module `M`, with surjective augmentation
`aug : F₀ →ₗ[S] M` whose kernel equals `im(d₀)`. -/
structure GradedFreeResolution {k : Type*} [Field k] {n : ℕ}
    (M : Type*) [AddCommGroup M] [Module (Poly k n) M]
    extends GradedFreeComplex k n where
  aug : ((term 0).Idx → Poly k n) →ₗ[Poly k n] M
  aug_surj : Function.Surjective aug
  exact_zero : LinearMap.ker aug = LinearMap.range (d 0).mulVecLin
  exact_pos : toGradedFreeComplex.ExactPos

/-- A homogeneous chain map `η : G → P` of internal degree `δ`. -/
structure GradedChainMap {k : Type*} [Field k] {n : ℕ}
    (G P : GradedFreeComplex k n) (δ : ℤ) where
  f : ∀ i, Matrix (P.term i).Idx (G.term i).Idx (Poly k n)
  f_homog : ∀ i, IsHomogMat (G.term i) (P.term i) δ (f i)
  comm : ∀ i, P.d i * f (i + 1) = f i * G.d i

/-- A linear `q`-plane section of `S = k[x₁, ..., xₙ]` over a field extension `K / k`,
together with a homogeneous `R`-regular sequence `y₁, ..., y_q ∈ J_K R` of positive degrees. -/
structure LinearSectionData (k : Type*) [Field k] (n : ℕ) (J : Ideal (Poly k n)) (q : ℕ) where
  K : Type
  [fieldK : Field K]
  ι : k →+* K
  π : Poly K n →ₐ[K] Poly K q
  π_linear : ∀ i, (π (MvPolynomial.X i)).IsHomogeneous 1
  π_surj : Function.Surjective π
  y : Fin q → Poly K q
  degY : Fin q → ℕ
  degY_pos : ∀ j, 0 < degY j
  y_homog : ∀ j, (y j).IsHomogeneous (degY j)
  y_mem : ∀ j, y j ∈ (J.map (MvPolynomial.map ι)).map π.toRingHom
  y_reg : RingTheory.Sequence.IsWeaklyRegular (Poly K q) (List.ofFn y)

attribute [instance] LinearSectionData.fieldK

/-- Classical commutative-algebra existence of a finite-colength linear `q`-plane section
over an extension field `K / k` (prime avoidance over an infinite field extension, e.g.
taking high powers of the coordinates of the `q`-plane as homogeneous parameters). -/
def HasLinearSection (k : Type*) [Field k] (n : ℕ) (J : Ideal (Poly k n)) (q : ℕ) : Prop :=
  Nonempty (LinearSectionData k n J q)

/-- The composite ring homomorphism `S = k[x₁,...,xₙ] →+* R = K[t₁,...,t_q]` of a linear section. -/
def LinearSectionData.ringHom {k : Type*} [Field k] {n q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) : Poly k n →+* Poly sec.K q :=
  sec.π.toRingHom.comp (MvPolynomial.map sec.ι)

/-- The Artinian quotient ring `B = R / (y₁, ..., y_q)` associated to a linear section. -/
abbrev LinearSectionData.quotRing {k : Type*} [Field k] {n q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) :=
  Poly sec.K q ⧸ Ideal.ofList (List.ofFn sec.y)

/-- The composite ring homomorphism `S →+* B = R / (y₁, ..., y_q)`. -/
def LinearSectionData.quotHom {k : Type*} [Field k] {n q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) : Poly k n →+* sec.quotRing :=
  (Ideal.Quotient.mk (Ideal.ofList (List.ofFn sec.y))).comp sec.ringHom

/-- The degree-`t` graded piece `B_t` of `B = R / (y₁, ..., y_q)` as a `K`-subspace of `B`
(zero for `t < 0`). -/
def LinearSectionData.quotGradedPiece {k : Type*} [Field k] {n q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) (t : ℤ) : Submodule sec.K sec.quotRing :=
  if 0 ≤ t then
    (MvPolynomial.homogeneousSubmodule (Fin q) sec.K t.toNat).map
      (Ideal.Quotient.mkₐ sec.K (Ideal.ofList (List.ofFn sec.y))).toLinearMap
  else
    ⊥

/-- Nonvanishing of `η_q ⊗_S B` for a chain map `η : G → P` and a linear section `sec`. -/
def mapModSectionNonzero {k : Type*} [Field k] {n q : ℕ} {J : Ideal (Poly k n)}
    {G P : GradedFreeComplex k n} {δ : ℤ} (η : GradedChainMap G P δ)
    (sec : LinearSectionData k n J q) : Prop :=
  (η.f q).map sec.quotHom ≠ 0

/-- Basic helper lemmas on `PolyHomogInt`, `homMaxIdeal`, `GradedFreeMod`, and `LinearSectionData`. -/
lemma mem_homMaxIdeal_iff {k : Type*} [CommRing k] {n : ℕ} {f : Poly k n} :
    f ∈ homMaxIdeal k n ↔ MvPolynomial.constantCoeff f = 0 :=
  Iff.rfl

lemma polyHomogInt_zero {k : Type*} [CommSemiring k] {n : ℕ} (m : ℤ) :
    PolyHomogInt (0 : Poly k n) m := by
  unfold PolyHomogInt
  split_ifs
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · rfl

lemma polyHomogInt_one {k : Type*} [CommSemiring k] {n : ℕ} :
    PolyHomogInt (1 : Poly k n) 0 := by
  simp [PolyHomogInt, MvPolynomial.isHomogeneous_one]

lemma polyHomogInt_C {k : Type*} [CommSemiring k] {n : ℕ} (c : k) :
    PolyHomogInt (MvPolynomial.C c : Poly k n) 0 := by
  simp [PolyHomogInt, MvPolynomial.isHomogeneous_C]

lemma polyHomogInt_of_isHomogeneous {k : Type*} [CommSemiring k] {n : ℕ}
    {f : Poly k n} {d : ℕ} (hf : f.IsHomogeneous d) :
    PolyHomogInt f (d : ℤ) := by
  simp [PolyHomogInt, hf]

lemma polyHomogInt_nonneg_of_ne_zero {k : Type*} [CommSemiring k] {n : ℕ}
    {f : Poly k n} {m : ℤ} (hm : PolyHomogInt f m) (hf : f ≠ 0) : 0 ≤ m := by
  by_contra h
  unfold PolyHomogInt at hm
  simp only [h, ↓reduceIte] at hm
  exact hf hm

lemma polyHomogInt_add {k : Type*} [CommSemiring k] {n : ℕ}
    {f g : Poly k n} {m : ℤ} (hf : PolyHomogInt f m) (hg : PolyHomogInt g m) :
    PolyHomogInt (f + g) m := by
  unfold PolyHomogInt at hf hg ⊢
  by_cases h : 0 ≤ m
  · simp only [h, ↓reduceIte] at hf hg ⊢
    exact hf.add hg
  · simp only [h, ↓reduceIte] at hf hg ⊢
    simp [hf, hg]

lemma polyHomogInt_neg {k : Type*} [CommRing k] {n : ℕ}
    {f : Poly k n} {m : ℤ} (hf : PolyHomogInt f m) :
    PolyHomogInt (-f) m := by
  unfold PolyHomogInt at hf ⊢
  by_cases h : 0 ≤ m
  · simp only [h, ↓reduceIte] at hf ⊢
    exact hf.neg
  · simp only [h, ↓reduceIte] at hf ⊢
    simp [hf]

lemma polyHomogInt_sub {k : Type*} [CommRing k] {n : ℕ}
    {f g : Poly k n} {m : ℤ} (hf : PolyHomogInt f m) (hg : PolyHomogInt g m) :
    PolyHomogInt (f - g) m := by
  rw [sub_eq_add_neg]
  exact polyHomogInt_add hf (polyHomogInt_neg hg)

lemma polyHomogInt_mul {k : Type*} [CommSemiring k] {n : ℕ}
    {f g : Poly k n} {m₁ m₂ : ℤ} (hf : PolyHomogInt f m₁) (hg : PolyHomogInt g m₂) :
    PolyHomogInt (f * g) (m₁ + m₂) := by
  by_cases h₁ : 0 ≤ m₁
  · by_cases h₂ : 0 ≤ m₂
    · have h₁₂ : 0 ≤ m₁ + m₂ := add_nonneg h₁ h₂
      unfold PolyHomogInt at hf hg ⊢
      simp only [h₁, ↓reduceIte] at hf
      simp only [h₂, ↓reduceIte] at hg
      simp only [h₁₂, ↓reduceIte]
      have hto : (m₁ + m₂).toNat = m₁.toNat + m₂.toNat := Int.toNat_add h₁ h₂
      rw [hto]
      exact hf.mul hg
    · unfold PolyHomogInt at hg
      simp only [h₂, ↓reduceIte] at hg
      rw [hg, mul_zero]
      exact polyHomogInt_zero _
  · unfold PolyHomogInt at hf
    simp only [h₁, ↓reduceIte] at hf
    rw [hf, zero_mul]
    exact polyHomogInt_zero _

lemma polyHomogInt_sum {k : Type*} [CommSemiring k] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Poly k n) (m : ℤ) (hf : ∀ i ∈ s, PolyHomogInt (f i) m) :
    PolyHomogInt (∑ i ∈ s, f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyHomogInt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact polyHomogInt_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma constantCoeff_eq_zero_of_isHomogeneous_pos {k : Type*} [CommRing k] {n : ℕ}
    {f : Poly k n} {d : ℕ} (hf : f.IsHomogeneous d) (hd : 0 < d) :
    MvPolynomial.constantCoeff f = 0 := by
  rw [MvPolynomial.constantCoeff_eq]
  exact hf.coeff_eq_zero (by simpa using hd.ne)

lemma LinearSectionData.pi_isHomogeneous {k : Type*} [Field k] {n q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) {f : Poly sec.K n} {d : ℕ} (hf : f.IsHomogeneous d) :
    (sec.π f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hdeg : m.degree = d := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hm) (hf.coeff_eq_zero hne)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : (sec.π (MvPolynomial.C (f.coeff m))).IsHomogeneous 0 := by
    have : sec.π (MvPolynomial.C (f.coeff m)) =
        MvPolynomial.C (f.coeff m) := by
      simp [MvPolynomial.algebraMap_eq]
    rw [this]
    exact MvPolynomial.isHomogeneous_C _ _
  have hprod : (∏ i ∈ m.support, sec.π (MvPolynomial.X i ^ m i)).IsHomogeneous (∑ i ∈ m.support, m i) := by
    clear hdeg hm hf hC
    induction m.support using Finset.induction_on with
    | empty => simp [MvPolynomial.isHomogeneous_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hpow : (sec.π (MvPolynomial.X a ^ m a)).IsHomogeneous (m a) := by
        rw [map_pow]
        simpa using (sec.π_linear a).pow (m a)
      exact hpow.mul ih
  have hsum : ∑ i ∈ m.support, m i = d := hdeg
  rw [hsum] at hprod
  simpa using hC.mul hprod

lemma LinearSectionData.constantCoeff_pi {k : Type*} [Field k] {n q : ℕ} {J : Ideal (Poly k n)}
    (sec : LinearSectionData k n J q) (f : Poly sec.K n) :
    MvPolynomial.constantCoeff (sec.π f) = MvPolynomial.constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h1 : sec.π (MvPolynomial.C a) = MvPolynomial.C a := by
      simp [MvPolynomial.algebraMap_eq]
    simp [h1]
  | add p₁ p₂ hp₁ hp₂ =>
    simp [map_add, hp₁, hp₂]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.constantCoeff_X, mul_zero]
    have hX : MvPolynomial.constantCoeff (sec.π (MvPolynomial.X i)) = 0 :=
      constantCoeff_eq_zero_of_isHomogeneous_pos (sec.π_linear i) Nat.zero_lt_one
    rw [hX, mul_zero]

lemma LinearSectionData.constantCoeff_ringHom {k : Type*} [Field k] {n q : ℕ}
    {J : Ideal (Poly k n)} (sec : LinearSectionData k n J q) (f : Poly k n) :
    MvPolynomial.constantCoeff (sec.ringHom f) = sec.ι (MvPolynomial.constantCoeff f) := by
  simp [LinearSectionData.ringHom, sec.constantCoeff_pi, MvPolynomial.constantCoeff_map]

lemma GradedFreeMod.le_maxShift {k : Type*} [Field k] {n : ℕ}
    (V : GradedFreeMod k n) (a : V.Idx) :
    (V.shift a : WithBot ℤ) ≤ V.maxShift :=
  Finset.le_sup (f := fun x : V.Idx => (V.shift x : WithBot ℤ)) (Finset.mem_univ a)

lemma GradedFreeMod.exists_maxShift_of_rank_pos {k : Type*} [Field k] {n : ℕ}
    (V : GradedFreeMod k n) (hpos : 0 < V.rank) :
    ∃ a : V.Idx, V.maxShift = (V.shift a : WithBot ℤ) := by
  have hne : (Finset.univ : Finset V.Idx).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp hpos
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun x : V.Idx => (V.shift x : WithBot ℤ))
  exact ⟨a, ha⟩

lemma GradedFreeMod.maxShift_single {k : Type*} [Field k] {n : ℕ} (d : ℤ) :
    (GradedFreeMod.single (k := k) (n := n) d).maxShift = (d : WithBot ℤ) := by
  change (Finset.univ : Finset Unit).sup (fun _ => (d : WithBot ℤ)) = (d : WithBot ℤ)
  rw [Finset.univ_unique, Finset.sup_singleton]

end McCulloughShift
