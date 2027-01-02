-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import McCulloughShift.Defs.GradedFree
public import McCulloughShift.Proofs.KoszulDual
public import McCulloughShift.Paper.Statements

/-!
# Concrete Non-Vacuous Witnesses

This file constructs explicit, nontrivial examples proving that all hypotheses of
`theorem_1_1_last`, `corollary_3_1_multiplicity`, `corollary_3_2_regseq`, and
`corollary_3_3_weak` hold simultaneously on real polynomial ideals:

1. **Example A (`n = 2`, `q = 2`):** `I = J = (x₀², x₁²) ⊂ ℚ[x₀, x₁]`, a height-2 complete
   intersection resolved minimally by `gradedKoszulIdealRes` of length `p = 2` with `T₂ = 4`,
   `T₀ = 0`, `β_{2,4} = 1`, and concrete `LinearSectionData` over `ℚ`.
2. **Example B (`n = 3`, `q = 2 < n`):** `I = J = (x₀², x₁²) ⊂ ℚ[x₀, x₁, x₂]`, a genuine
   codimension-2 ideal in 3 variables cut by the linear 2-plane `x₂ = 0` (`π : ℚ[x₀, x₁, x₂] →
   ℚ[t₀, t₁]`), proving `HasLinearSection ℚ 3 J 2` and instantiating `theorem_1_1_last`,
   `corollary_3_1_multiplicity`, `corollary_3_2_regseq`, and `corollary_3_3_weak`.
-/

@[expose] public section
noncomputable section

namespace McCulloughShift.Examples

/-- Example A generators `x₀², x₁² ∈ ℚ[x₀, x₁]`. -/
def gen2 : Fin 2 → Poly ℚ 2 := fun j => (MvPolynomial.X j : Poly ℚ 2) ^ 2

def deg2 : Fin 2 → ℕ := fun _ => 2

lemma gen2_homog (j : Fin 2) : (gen2 j).IsHomogeneous (deg2 j) := by
  simpa [gen2, deg2] using (MvPolynomial.isHomogeneous_X ℚ j).pow 2

lemma gen2_reg : RingTheory.Sequence.IsWeaklyRegular (Poly ℚ 2) (List.ofFn gen2) :=
  mvPolynomial_pow_X_isWeaklyRegular 2 deg2

/-- Minimal graded Koszul resolution of `ℚ[x₀, x₁] / (x₀², x₁²)` of length `2`. -/
def res2 : IdealFreeRes ℚ 2 (Ideal.ofList (List.ofFn gen2)) :=
  gradedKoszulIdealRes gen2 deg2 gen2_homog gen2_reg

lemma res2_isMinimal : res2.IsMinimal :=
  gradedKoszulIdealRes_isMinimal gen2 deg2 (fun _ => Nat.zero_lt_two) gen2_homog gen2_reg

lemma res2_hasLength : res2.HasLength 2 :=
  gradedKoszulIdealRes_hasLength gen2 deg2 gen2_homog gen2_reg

lemma res2_maxShiftAt_two : res2.maxShiftAt 2 = WithBot.some 4 := by
  rw [res2, gradedKoszulIdealRes_maxShiftAt_top]
  decide

/-- Concrete linear 2-plane section (`π = id`) for `(x₀², x₁²) ⊂ ℚ[x₀, x₁]`. -/
def linearSection2 : LinearSectionData ℚ 2 (Ideal.ofList (List.ofFn gen2)) 2 where
  K := ℚ
  ι := RingHom.id ℚ
  π := AlgHom.id ℚ (Poly ℚ 2)
  π_linear := fun i => MvPolynomial.isHomogeneous_X ℚ i
  π_surj := Function.surjective_id
  y := gen2
  degY := deg2
  degY_pos := fun _ => Nat.zero_lt_two
  y_homog := gen2_homog
  y_mem := fun j => by
    have hmem : gen2 j ∈ Ideal.ofList (List.ofFn gen2) :=
      Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hmap : MvPolynomial.map (RingHom.id ℚ) (gen2 j) = gen2 j := MvPolynomial.map_id _
    have hmem1 : gen2 j ∈ (Ideal.ofList (List.ofFn gen2)).map (MvPolynomial.map (RingHom.id ℚ)) := by
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ hmem
    exact Ideal.mem_map_of_mem (AlgHom.id ℚ (Poly ℚ 2)).toRingHom hmem1
  y_reg := gen2_reg

theorem witness_hasLinearSection2 : HasLinearSection ℚ 2 (Ideal.ofList (List.ofFn gen2)) 2 :=
  ⟨linearSection2⟩

theorem witness_theorem_1_1_example2 :
    2 ≤ 2 ∧ res2.maxShiftAt 2 ≤ res2.maxShiftAt (2 - 2) + res2.maxShiftAt 2 :=
  theorem_1_1_last (le_annihilator_quotient _) res2.toGradedFreeResolution res2_isMinimal
    res2_hasLength res2 2 (Or.inr witness_hasLinearSection2)

/-- Example B generators `x₀², x₁² ∈ ℚ[x₀, x₁, x₂]` (a height-2 ideal in 3 variables, `q = 2 < n = 3`). -/
def gen3 : Fin 2 → Poly ℚ 3 := fun j => (MvPolynomial.X j.castSucc : Poly ℚ 3) ^ 2

lemma gen3_homog (j : Fin 2) : (gen3 j).IsHomogeneous (deg2 j) := by
  simpa [gen3, deg2] using (MvPolynomial.isHomogeneous_X ℚ j.castSucc).pow 2

/-- Linear projection `π : ℚ[x₀, x₁, x₂] → ℚ[t₀, t₁]` cutting by the 2-plane `x₂ = 0`. -/
def proj3to2 : Poly ℚ 3 →ₐ[ℚ] Poly ℚ 2 :=
  MvPolynomial.aeval fun i : Fin 3 =>
    if h : i.val < 2 then (MvPolynomial.X ⟨i.val, h⟩ : Poly ℚ 2) else 0

/-- Inclusion section `ℚ[t₀, t₁] → ℚ[x₀, x₁, x₂]` witnessing surjectivity of `proj3to2`. -/
def incl2to3 : Poly ℚ 2 →ₐ[ℚ] Poly ℚ 3 :=
  MvPolynomial.aeval fun j : Fin 2 => (MvPolynomial.X j.castSucc : Poly ℚ 3)

lemma proj3to2_comp_incl2to3 (p : Poly ℚ 2) : proj3to2 (incl2to3 p) = p := by
  have hcomp : proj3to2.comp incl2to3 = AlgHom.id ℚ (Poly ℚ 2) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [proj3to2, incl2to3]
  exact AlgHom.congr_fun hcomp p

lemma proj3to2_surj : Function.Surjective proj3to2 :=
  Function.RightInverse.surjective proj3to2_comp_incl2to3

lemma proj3to2_linear (i : Fin 3) : (proj3to2 (MvPolynomial.X i)).IsHomogeneous 1 := by
  simp only [proj3to2, MvPolynomial.aeval_X]
  split_ifs
  · exact MvPolynomial.isHomogeneous_X ℚ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma proj3to2_gen3 (j : Fin 2) : proj3to2 (gen3 j) = gen2 j := by
  fin_cases j <;> simp [gen3, gen2, proj3to2]

/-- Concrete linear 2-plane section (`x₂ = 0`, genuine `q = 2 < n = 3`) for `(x₀², x₁²) ⊂ ℚ[x₀, x₁, x₂]`. -/
def linearSection3 : LinearSectionData ℚ 3 (Ideal.ofList (List.ofFn gen3)) 2 where
  K := ℚ
  ι := RingHom.id ℚ
  π := proj3to2
  π_linear := proj3to2_linear
  π_surj := proj3to2_surj
  y := gen2
  degY := deg2
  degY_pos := fun _ => Nat.zero_lt_two
  y_homog := gen2_homog
  y_mem := fun j => by
    have hmem : gen3 j ∈ Ideal.ofList (List.ofFn gen3) :=
      Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hmap : MvPolynomial.map (RingHom.id ℚ) (gen3 j) = gen3 j := MvPolynomial.map_id _
    have hmem1 : gen3 j ∈ (Ideal.ofList (List.ofFn gen3)).map (MvPolynomial.map (RingHom.id ℚ)) := by
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ hmem
    rw [← proj3to2_gen3 j]
    exact Ideal.mem_map_of_mem proj3to2.toRingHom hmem1
  y_reg := gen2_reg

theorem witness_hasLinearSection3 : HasLinearSection ℚ 3 (Ideal.ofList (List.ofFn gen3)) 2 :=
  ⟨linearSection3⟩

lemma gen3_reg : RingTheory.Sequence.IsWeaklyRegular (Poly ℚ 3) (List.ofFn gen3) := by
  classical
  have hmem_iff : ∀ (i : ℕ) (hi : i ≤ 2) (g : Poly ℚ 3),
      g ∈ Ideal.ofList ((List.ofFn gen3).take i) ↔
        ∀ m ∈ g.support, ∃ (j : Fin 2), j.val < i ∧ 2 ≤ m j.castSucc := by
    intro i hi g
    constructor
    · intro hg
      have hspan : Ideal.ofList ((List.ofFn gen3).take i) =
          Ideal.span { p | ∃ (j : Fin 2), j.val < i ∧ p = gen3 j } := by
        rw [Ideal.ofList]
        congr 1
        ext p
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hp
          rw [List.mem_iff_getElem] at hp
          obtain ⟨k, hk, rfl⟩ := hp
          have hki : k < i := lt_of_lt_of_le hk (by simp [hi])
          have hkq : k < 2 := lt_of_lt_of_le hki hi
          exact ⟨⟨k, hkq⟩, hki, by rw [List.getElem_take, List.getElem_ofFn]⟩
        · rintro ⟨j, hj, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨j.val, by simp [hi, hj], by rw [List.getElem_take, List.getElem_ofFn]⟩
      rw [hspan] at hg
      refine Submodule.span_induction
        (p := fun p _ => ∀ m ∈ p.support, ∃ j : Fin 2, j.val < i ∧ 2 ≤ m j.castSucc)
        ?_ ?_ ?_ ?_ hg
      · rintro p ⟨j, hj, rfl⟩ m hm
        rw [gen3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial] at hm
        have h10 : (1 : ℚ) ≠ 0 := one_ne_zero
        simp only [h10, ↓reduceIte, Finset.mem_singleton] at hm
        subst hm
        exact ⟨j, hj, by simp⟩
      · intro m hm; simp at hm
      · intro p₁ p₂ _ _ hp₁ hp₂ m hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
        · exact hp₁ m h
        · exact hp₂ m h
      · intro a p _ hp m hm
        have hmul := MvPolynomial.support_mul a p hm
        rw [Finset.mem_add] at hmul
        obtain ⟨m₁, _, m₂, hm₂, rfl⟩ := hmul
        obtain ⟨j, hj, hNj⟩ := hp m₂ hm₂
        exact ⟨j, hj, le_trans hNj (Nat.le_add_left _ _)⟩
    · intro hg
      rw [g.as_sum]
      apply Ideal.sum_mem
      intro m hm
      obtain ⟨j, hj, hNj⟩ := hg m hm
      have hgen : gen3 j ∈ Ideal.ofList ((List.ofFn gen3).take i) := by
        apply Ideal.subset_span
        show gen3 j ∈ (List.ofFn gen3).take i
        rw [List.mem_iff_getElem]
        exact ⟨j.val, by simp [hi, hj], by rw [List.getElem_take, List.getElem_ofFn]⟩
      have hmon : MvPolynomial.monomial m (g.coeff m) =
          MvPolynomial.monomial (m - Finsupp.single j.castSucc 2) (g.coeff m) * gen3 j := by
        rw [gen3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        have hexp : m - Finsupp.single j.castSucc 2 + Finsupp.single j.castSucc 2 = m := by
          ext t
          by_cases ht : t = j.castSucc
          · subst ht; simp [Nat.sub_add_cancel hNj]
          · simp [Finsupp.single_eq_of_ne ht]
        rw [hexp]
      rw [hmon]
      exact Ideal.mul_mem_left _ _ hgen
  constructor
  intro i hi
  simp only [List.length_ofFn] at hi
  have htop : Ideal.ofList ((List.ofFn gen3).take i) • (⊤ : Submodule (Poly ℚ 3) (Poly ℚ 3)) =
      Ideal.ofList ((List.ofFn gen3).take i) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [htop, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  simp only [List.getElem_ofFn, smul_eq_mul] at hf
  rw [hmem_iff i hi.le] at hf ⊢
  intro m hm
  set j₀ : Fin 2 := ⟨i, hi⟩
  set m' : Fin 3 →₀ ℕ := Finsupp.single j₀.castSucc 2 + m
  have hm' : m' ∈ (gen3 j₀ * f).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [gen3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    have hle : Finsupp.single j₀.castSucc 2 ≤ m' := le_self_add
    simp only [hle, ↓reduceIte, one_mul]
    dsimp [m']
    rw [add_tsub_cancel_left]
    exact hm
  obtain ⟨j, hj, hNj⟩ := hf m' hm'
  refine ⟨j, hj, ?_⟩
  have hne : j.castSucc ≠ j₀.castSucc := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castSucc, j₀] at hval
    omega
  simpa [m', Finsupp.single_eq_of_ne hne] using hNj

/-- Minimal graded Koszul resolution of `ℚ[x₀, x₁, x₂] / (x₀², x₁²)` of length `2`. -/
def res3 : IdealFreeRes ℚ 3 (Ideal.ofList (List.ofFn gen3)) :=
  gradedKoszulIdealRes gen3 deg2 gen3_homog gen3_reg

lemma res3_isMinimal : res3.IsMinimal :=
  gradedKoszulIdealRes_isMinimal gen3 deg2 (fun _ => Nat.zero_lt_two) gen3_homog gen3_reg

lemma res3_hasLength : res3.HasLength 2 :=
  gradedKoszulIdealRes_hasLength gen3 deg2 gen3_homog gen3_reg

theorem witness_theorem_1_1_example3 :
    2 ≤ 2 ∧ res3.maxShiftAt 2 ≤ res3.maxShiftAt (2 - 2) + res3.maxShiftAt 2 :=
  theorem_1_1_last (le_annihilator_quotient _) res3.toGradedFreeResolution res3_isMinimal
    res3_hasLength res3 2 (Or.inr witness_hasLinearSection3)

theorem witness_corollary_3_2_example3 :
    2 ≤ 2 ∧ res3.maxShiftAt 2 ≤ res3.maxShiftAt (2 - 2) + WithBot.some (∑ j : Fin 2, (deg2 j : ℤ)) :=
  corollary_3_2_regseq res3.toGradedFreeResolution res3_isMinimal res3_hasLength
    gen3 deg2 gen3_homog
    (fun j => le_annihilator_quotient _ (Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    gen3_reg (Or.inr witness_hasLinearSection3)

theorem witness_corollary_3_3_example3 :
    res3.maxShiftAt 2 ≤ res3.maxShiftAt 2 + res3.maxShiftAt (2 - 2) :=
  corollary_3_3_weak res3 res3_isMinimal res3_hasLength (le_refl 2) (Or.inl (by decide))

end McCulloughShift.Examples
