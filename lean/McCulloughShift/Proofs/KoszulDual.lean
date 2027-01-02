-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import McCulloughShift.Defs.GradedFree

/-!
# Koszul Complexes, Dual Exactness, and Monomial Power Regular Sequences

This file builds the Koszul complex `koszulD y` for `y : Fin q → R` using the explicit
cast-free index family `koszulIdx q i`:
- `koszulIdx q 0 = Unit` definitionally for any `q`,
- `koszulIdx (q + 1) (i + 1) = koszulIdx q (i + 1) ⊕ koszulIdx q i` definitionally for any `q, i`.

This gives:
1. Functorial base change `(koszulD y i).map φ = koszulD (φ ∘ y) i` with zero casts.
2. Positive-degree homology exactness (`koszulD_exact`) for weakly regular sequences.
3. Dual Koszul cohomology exactness in all degrees `< q` and top-degree coboundary image
   `Ideal.ofList (List.ofFn y)` (`koszulD_dual_exact_and_top`), by the same cone induction.
4. Proof that `(X₀^{N₀}, ..., X_{q-1}^{N_{q-1}})` is a weakly regular sequence in `K[t₀, ..., t_{q-1}]`.
5. The graded minimal Koszul resolution `gradedKoszulIdealRes` of `S / (f₁, ..., f_q)` with
   `maxShiftAt q = ∑ j, degF j`.
-/

@[expose] public section
noncomputable section

namespace McCulloughShift

/-- Positive-degree index type for homological degree `i + 1` of the Koszul complex on `q` elements. -/
def koszulPos : ℕ → ℕ → Type
  | 0, _ => Empty
  | q + 1, i => koszulPos q i ⊕ Nat.casesOn i Unit (koszulPos q)

/-- Index type for homological degree `i` of the Koszul complex on `q` elements.
Both `koszulIdx q 0 = Unit` and `koszulIdx (q + 1) (i + 1) = koszulIdx q (i + 1) ⊕ koszulIdx q i`
hold definitionally (`rfl`) for all `q` and `i`. -/
abbrev koszulIdx (q : ℕ) (i : ℕ) : Type :=
  Nat.casesOn i Unit (koszulPos q)

@[reducible] instance koszulPos_fintype : ∀ q i, Fintype (koszulPos q i)
  | 0, _ => inferInstanceAs (Fintype Empty)
  | q + 1, i =>
    letI : Fintype (koszulPos q i) := koszulPos_fintype q i
    letI : Fintype (Nat.casesOn i Unit (koszulPos q)) :=
      Nat.casesOn (motive := fun j => Fintype (Nat.casesOn j Unit (koszulPos q)))
        i (inferInstanceAs (Fintype Unit)) (koszulPos_fintype q)
    inferInstanceAs (Fintype (koszulPos q i ⊕ Nat.casesOn i Unit (koszulPos q)))

@[reducible] instance koszulPos_decEq : ∀ q i, DecidableEq (koszulPos q i)
  | 0, _ => inferInstanceAs (DecidableEq Empty)
  | q + 1, i =>
    letI : DecidableEq (koszulPos q i) := koszulPos_decEq q i
    letI : DecidableEq (Nat.casesOn i Unit (koszulPos q)) :=
      Nat.casesOn (motive := fun j => DecidableEq (Nat.casesOn j Unit (koszulPos q)))
        i (inferInstanceAs (DecidableEq Unit)) (koszulPos_decEq q)
    inferInstanceAs (DecidableEq (koszulPos q i ⊕ Nat.casesOn i Unit (koszulPos q)))

@[reducible] instance koszulIdx_fintype (q i : ℕ) : Fintype (koszulIdx q i) :=
  Nat.casesOn (motive := fun j => Fintype (koszulIdx q j))
    i (inferInstanceAs (Fintype Unit)) (koszulPos_fintype q)

@[reducible] instance koszulIdx_decEq (q i : ℕ) : DecidableEq (koszulIdx q i) :=
  Nat.casesOn (motive := fun j => DecidableEq (koszulIdx q j))
    i (inferInstanceAs (DecidableEq Unit)) (koszulPos_decEq q)

/-- Canonical unique top generator of `koszulIdx q q`. -/
def koszulTop : ∀ q, koszulIdx q q
  | 0 => ()
  | q + 1 => Sum.inr (koszulTop q)

lemma koszulIdx_isEmpty_gt : ∀ q i, q < i → IsEmpty (koszulIdx q i)
  | 0, 0, h => by omega
  | 0, _ + 1, _ => inferInstanceAs (IsEmpty Empty)
  | q + 1, 0, h => by omega
  | q + 1, i + 1, h => by
    have : IsEmpty (koszulIdx q (i + 1)) := koszulIdx_isEmpty_gt q (i + 1) (by omega)
    have : IsEmpty (koszulIdx q i) := koszulIdx_isEmpty_gt q i (by omega)
    exact instIsEmptySum

lemma koszulIdx_top_subsingleton : ∀ q, Subsingleton (koszulIdx q q)
  | 0 => inferInstanceAs (Subsingleton Unit)
  | q + 1 => by
    have hemp : IsEmpty (koszulIdx q (q + 1)) := koszulIdx_isEmpty_gt q (q + 1) (by omega)
    have ih : Subsingleton (koszulIdx q q) := koszulIdx_top_subsingleton q
    constructor
    intro a b
    cases a with
    | inl a => exact (hemp.false a).elim
    | inr a =>
      cases b with
      | inl b => exact (hemp.false b).elim
      | inr b => exact congrArg Sum.inr (ih.elim a b)

/-- Differential `d i : koszulIdx q (i + 1) → koszulIdx q i` of the Koszul complex on `y : Fin q → R`. -/
def koszulD {R : Type*} [CommRing R] : ∀ {q : ℕ} (_y : Fin q → R) (i : ℕ),
    Matrix (koszulIdx q i) (koszulIdx q (i + 1)) R
  | 0, _, 0 => Matrix.of fun _ j => Empty.elim j
  | 0, _, _ + 1 => Matrix.of fun _ j => Empty.elim j
  | _ + 1, y, 0 =>
    Matrix.of fun r c => Sum.casesOn c (koszulD (Fin.init y) 0 r) (fun _ => y (Fin.last _))
  | _ + 1, y, i + 1 =>
    Matrix.fromBlocks (koszulD (Fin.init y) (i + 1))
      (y (Fin.last _) • (1 : Matrix (koszulIdx _ (i + 1)) (koszulIdx _ (i + 1)) R))
      0 (-(koszulD (Fin.init y) i))

lemma koszulD_sq {R : Type*} [CommRing R] : ∀ {q : ℕ} (y : Fin q → R) (i : ℕ),
    koszulD y i * koszulD y (i + 1) = 0
  | 0, _, _ => by
    ext r c; exact Empty.elim c
  | q + 1, y, 0 => by
    ext r c
    have hr : r = () := Subsingleton.elim (α := Unit) r ()
    subst hr
    change ∑ x : koszulIdx q 1 ⊕ Unit, koszulD y 0 () x * koszulD y 1 x c = 0
    rw [Fintype.sum_sum_type]
    cases c with
    | inl c₁ =>
      have h := congrFun (congrFun (koszulD_sq (Fin.init y) 0) ()) c₁
      simp only [Matrix.mul_apply, Matrix.zero_apply] at h
      have h2 : ∑ x : Unit, koszulD y 0 () (Sum.inr x) * koszulD y 1 (Sum.inr x) (Sum.inl c₁) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [koszulD]
      rw [h2, add_zero]
      exact h
    | inr c₂ =>
      have h1 : ∑ x : koszulIdx q 1, koszulD y 0 () (Sum.inl x) * koszulD y 1 (Sum.inl x) (Sum.inr c₂) =
          koszulD (Fin.init y) 0 () c₂ * y (Fin.last q) := by
        have hterm : ∀ x : koszulIdx q 1,
            koszulD y 0 () (Sum.inl x) * koszulD y 1 (Sum.inl x) (Sum.inr c₂) =
            if x = c₂ then koszulD (Fin.init y) 0 () x * y (Fin.last q) else 0 := by
          intro x
          change koszulD (Fin.init y) 0 () x *
            (y (Fin.last q) * (1 : Matrix (koszulIdx q 1) (koszulIdx q 1) R) x c₂) = _
          rw [Matrix.one_apply]
          split_ifs <;> simp
        simp [hterm]
      have h2 : ∑ x : Unit, koszulD y 0 () (Sum.inr x) * koszulD y 1 (Sum.inr x) (Sum.inr c₂) =
          y (Fin.last q) * -(koszulD (Fin.init y) 0 () c₂) := by
        rw [Finset.univ_unique, Finset.sum_singleton]
        rfl
      rw [h1, h2]; ring
  | q + 1, y, i + 1 => by
    ext r c
    change ∑ x : koszulIdx q (i + 2) ⊕ koszulIdx q (i + 1),
      koszulD y (i + 1) r x * koszulD y (i + 2) x c = 0
    rw [Fintype.sum_sum_type]
    cases r with
    | inl r₁ =>
      cases c with
      | inl c₁ =>
        have h := congrFun (congrFun (koszulD_sq (Fin.init y) (i + 1)) r₁) c₁
        simp only [Matrix.mul_apply, Matrix.zero_apply] at h
        have h2 : ∑ x : koszulIdx q (i + 1),
            koszulD y (i + 1) (Sum.inl r₁) (Sum.inr x) * koszulD y (i + 2) (Sum.inr x) (Sum.inl c₁) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [koszulD]
        rw [h2, add_zero]; exact h
      | inr c₂ =>
        have h1 : ∑ x : koszulIdx q (i + 2),
            koszulD y (i + 1) (Sum.inl r₁) (Sum.inl x) * koszulD y (i + 2) (Sum.inl x) (Sum.inr c₂) =
            koszulD (Fin.init y) (i + 1) r₁ c₂ * y (Fin.last q) := by
          simp [koszulD, Matrix.one_apply]
        have h2 : ∑ x : koszulIdx q (i + 1),
            koszulD y (i + 1) (Sum.inl r₁) (Sum.inr x) * koszulD y (i + 2) (Sum.inr x) (Sum.inr c₂) =
            y (Fin.last q) * -(koszulD (Fin.init y) (i + 1) r₁ c₂) := by
          simp [koszulD, Matrix.one_apply]
        rw [h1, h2]; ring
    | inr r₂ =>
      cases c with
      | inl c₁ =>
        have h1 : ∑ x : koszulIdx q (i + 2),
            koszulD y (i + 1) (Sum.inr r₂) (Sum.inl x) * koszulD y (i + 2) (Sum.inl x) (Sum.inl c₁) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [koszulD]
        have h2 : ∑ x : koszulIdx q (i + 1),
            koszulD y (i + 1) (Sum.inr r₂) (Sum.inr x) * koszulD y (i + 2) (Sum.inr x) (Sum.inl c₁) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [koszulD]
        rw [h1, h2, add_zero]
      | inr c₂ =>
        have h1 : ∑ x : koszulIdx q (i + 2),
            koszulD y (i + 1) (Sum.inr r₂) (Sum.inl x) * koszulD y (i + 2) (Sum.inl x) (Sum.inr c₂) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [koszulD]
        have h := congrFun (congrFun (koszulD_sq (Fin.init y) i) r₂) c₂
        simp only [Matrix.mul_apply, Matrix.zero_apply] at h
        rw [h1, zero_add]
        simpa [koszulD, Matrix.neg_apply, neg_mul_neg] using h

lemma koszulD_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    ∀ {q : ℕ} (y : Fin q → R) (i : ℕ),
      (koszulD y i).map φ = koszulD (φ ∘ y) i
  | 0, _, 0 => by ext r c; exact Empty.elim c
  | 0, _, _ + 1 => by ext r c; exact Empty.elim c
  | q + 1, y, 0 => by
    have ih := koszulD_map φ (Fin.init y) 0
    have hinit : φ ∘ Fin.init y = Fin.init (φ ∘ y) := rfl
    ext r c
    cases c with
    | inl c₁ =>
      change φ (koszulD (Fin.init y) 0 r c₁) = koszulD (Fin.init (φ ∘ y)) 0 r c₁
      simpa [hinit] using congrFun (congrFun ih r) c₁
    | inr c₂ =>
      change φ (y (Fin.last q)) = (φ ∘ y) (Fin.last q)
      rfl
  | q + 1, y, i + 1 => by
    have ih1 := koszulD_map φ (Fin.init y) (i + 1)
    have ih0 := koszulD_map φ (Fin.init y) i
    have hinit : φ ∘ Fin.init y = Fin.init (φ ∘ y) := rfl
    ext r c
    cases r with
    | inl r₁ =>
      cases c with
      | inl c₁ =>
        change φ (koszulD (Fin.init y) (i + 1) r₁ c₁) = koszulD (Fin.init (φ ∘ y)) (i + 1) r₁ c₁
        simpa [hinit] using congrFun (congrFun ih1 r₁) c₁
      | inr c₂ =>
        change φ ((y (Fin.last q) • (1 : Matrix (koszulIdx q (i + 1)) (koszulIdx q (i + 1)) R)) r₁ c₂) =
          ((φ ∘ y) (Fin.last q) • (1 : Matrix (koszulIdx q (i + 1)) (koszulIdx q (i + 1)) S)) r₁ c₂
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Function.comp_apply]
        split_ifs <;> simp
    | inr r₂ =>
      cases c with
      | inl c₁ =>
        change φ 0 = 0; exact map_zero φ
      | inr c₂ =>
        change φ (-(koszulD (Fin.init y) i r₂ c₂)) = -(koszulD (Fin.init (φ ∘ y)) i r₂ c₂)
        rw [map_neg]
        congr 1
        simpa [hinit] using congrFun (congrFun ih0 r₂) c₂

lemma koszulD_succ_d0_mulVec {R : Type*} [CommRing R] {q : ℕ} (y : Fin (q + 1) → R)
    (a : koszulIdx q 1 → R) (b : koszulIdx q 0 → R) :
    (koszulD y 0).mulVec (Sum.elim a b) =
      (koszulD (Fin.init y) 0).mulVec a + y (Fin.last q) • b := by
  ext r
  have hr : r = () := Subsingleton.elim (α := Unit) r ()
  subst hr
  change ∑ c : koszulIdx q 1 ⊕ Unit, koszulD y 0 () c * Sum.elim a b c = _
  rw [Fintype.sum_sum_type]
  have h2 : ∑ c : Unit, koszulD y 0 () (Sum.inr c) * Sum.elim a b (Sum.inr c) =
      y (Fin.last q) * b () := by
    rw [Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [h2]
  rfl

lemma koszulD_succ_dSucc_mulVec {R : Type*} [CommRing R] {q : ℕ} (y : Fin (q + 1) → R) (i : ℕ)
    (a : koszulIdx q (i + 2) → R) (b : koszulIdx q (i + 1) → R) :
    (koszulD y (i + 1)).mulVec (Sum.elim a b) =
      Sum.elim ((koszulD (Fin.init y) (i + 1)).mulVec a + y (Fin.last q) • b)
        (-((koszulD (Fin.init y) i).mulVec b)) := by
  ext r
  cases r with
  | inl r₁ =>
    change ∑ c : koszulIdx q (i + 2) ⊕ koszulIdx q (i + 1),
      (koszulD y (i + 1)) (Sum.inl r₁) c * Sum.elim a b c = _
    rw [Fintype.sum_sum_type]
    simp [koszulD, Matrix.mulVec, dotProduct, Matrix.one_apply, mul_comm]
  | inr r₂ =>
    change ∑ c : koszulIdx q (i + 2) ⊕ koszulIdx q (i + 1),
      (koszulD y (i + 1)) (Sum.inr r₂) c * Sum.elim a b c = _
    rw [Fintype.sum_sum_type]
    simp [koszulD, Matrix.mulVec, dotProduct, Matrix.neg_apply, Finset.sum_neg_distrib]

lemma koszulD_succ_d0_vecMul {R : Type*} [CommRing R] {q : ℕ} (y : Fin (q + 1) → R)
    (α : koszulIdx (q + 1) 0 → R) :
    Matrix.vecMul α (koszulD y 0) =
      Sum.elim (Matrix.vecMul α (koszulD (Fin.init y) 0)) (y (Fin.last q) • α) := by
  ext c
  cases c with
  | inl c₁ =>
    change ∑ r : Unit, α r * koszulD (Fin.init y) 0 r c₁ = _
    rfl
  | inr c₂ =>
    have hc : c₂ = () := Subsingleton.elim (α := Unit) c₂ ()
    subst hc
    change ∑ r : Unit, α r * y (Fin.last q) = y (Fin.last q) * α ()
    rw [Finset.univ_unique, Finset.sum_singleton, mul_comm]

lemma koszulD_succ_dSucc_vecMul {R : Type*} [CommRing R] {q : ℕ} (y : Fin (q + 1) → R) (i : ℕ)
    (α : koszulIdx (q + 1) (i + 1) → R) :
    Matrix.vecMul α (koszulD y (i + 1)) =
      Sum.elim (Matrix.vecMul (fun a => α (Sum.inl a)) (koszulD (Fin.init y) (i + 1)))
        (y (Fin.last q) • (fun a => α (Sum.inl a)) -
          Matrix.vecMul (fun b => α (Sum.inr b)) (koszulD (Fin.init y) i)) := by
  ext c
  cases c with
  | inl c₁ =>
    change ∑ r : koszulIdx q (i + 1) ⊕ koszulIdx q i,
      α r * (koszulD y (i + 1)) r (Sum.inl c₁) = _
    rw [Fintype.sum_sum_type]
    simp [koszulD, Matrix.vecMul, dotProduct]
  | inr c₂ =>
    change ∑ r : koszulIdx q (i + 1) ⊕ koszulIdx q i,
      α r * (koszulD y (i + 1)) r (Sum.inr c₂) = _
    rw [Fintype.sum_sum_type]
    have h1 : ∑ a : koszulIdx q (i + 1), α (Sum.inl a) * koszulD y (i + 1) (Sum.inl a) (Sum.inr c₂) =
        y (Fin.last q) * α (Sum.inl c₂) := by
      simp [koszulD, Matrix.one_apply, mul_ite, mul_one, mul_zero, mul_comm]
    have h2 : ∑ b : koszulIdx q i, α (Sum.inr b) * koszulD y (i + 1) (Sum.inr b) (Sum.inr c₂) =
        -(Matrix.vecMul (fun b => α (Sum.inr b)) (koszulD (Fin.init y) i) c₂) := by
      simp [koszulD, Matrix.vecMul, dotProduct, Matrix.neg_apply, Finset.sum_neg_distrib]
    rw [h1, h2]
    change y (Fin.last q) * α (Sum.inl c₂) +
      -(Matrix.vecMul (fun b => α (Sum.inr b)) (koszulD (Fin.init y) i) c₂) =
      y (Fin.last q) * α (Sum.inl c₂) -
      Matrix.vecMul (fun b => α (Sum.inr b)) (koszulD (Fin.init y) i) c₂
    ring

lemma list_ofFn_succ_last {α : Type*} {q : ℕ} (y : Fin (q + 1) → α) :
    List.ofFn y = List.ofFn (Fin.init y) ++ [y (Fin.last q)] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
    split_ifs with h
    · simp [Fin.init, Fin.castSucc]
    · have hi : i = q := by simp at h1; omega
      subst hi
      rfl

/-- Image of `koszulD y 0` is `Ideal.ofList (List.ofFn y)`. -/
lemma koszulD_imD0 {R : Type*} [CommRing R] : ∀ {q : ℕ} (y : Fin q → R) (r : R),
    r ∈ Ideal.ofList (List.ofFn y) ↔ ∃ v : koszulIdx q 1 → R, (koszulD y 0).mulVec v () = r
  | 0, y, r => by
    have hnil : List.ofFn y = [] := List.ofFn_zero
    rw [hnil, Ideal.ofList_nil, Ideal.mem_bot]
    constructor
    · rintro rfl
      refine ⟨Empty.elim, ?_⟩
      change ∑ i : Empty, (koszulD y 0) () i * Empty.elim i = 0
      simp
    · rintro ⟨v, hv⟩
      have h0 : (koszulD y 0).mulVec v () = 0 := by
        change ∑ i : Empty, (koszulD y 0) () i * v i = 0; simp
      rw [h0] at hv
      exact hv.symm
  | q + 1, y, r => by
    rw [list_ofFn_succ_last, Ideal.ofList_append, Ideal.ofList_singleton, Submodule.mem_sup]
    constructor
    · rintro ⟨r₁, hr₁, r₂, hr₂, rfl⟩
      obtain ⟨v₁, hv₁⟩ := (koszulD_imD0 (Fin.init y) r₁).mp hr₁
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr₂
      refine ⟨Sum.elim v₁ (fun _ => c), ?_⟩
      rw [koszulD_succ_d0_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv₁]
    · rintro ⟨v, hv⟩
      have hv_eq : v = Sum.elim (fun a => v (Sum.inl a)) (fun b => v (Sum.inr b)) := by
        ext z; cases z <;> rfl
      rw [hv_eq, koszulD_succ_d0_mulVec] at hv
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
      exact ⟨(koszulD (Fin.init y) 0).mulVec (fun a => v (Sum.inl a)) (),
        (koszulD_imD0 (Fin.init y) _).mpr ⟨_, rfl⟩,
        y (Fin.last q) * v (Sum.inr ()),
        Ideal.mem_span_singleton.mpr ⟨_, rfl⟩, hv⟩

private lemma isWeaklyRegular_init_and_last {R : Type*} [CommRing R] {q : ℕ}
    {y : Fin (q + 1) → R} (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn y)) :
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn (Fin.init y)) ∧
    ∀ r : R, y (Fin.last q) * r ∈ Ideal.ofList (List.ofFn (Fin.init y)) →
      r ∈ Ideal.ofList (List.ofFn (Fin.init y)) := by
  rw [list_ofFn_succ_last] at hreg
  constructor
  · constructor
    intro i hi
    have e := hreg.regular_mod_prev i (by simp only [List.length_append, List.length_singleton]; omega)
    rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at e
    exact e
  · have hstep := hreg.regular_mod_prev (List.ofFn (Fin.init y)).length (by simp)
    have hlast : (List.ofFn (Fin.init y) ++ [y (Fin.last q)])[(List.ofFn (Fin.init y)).length]'(by simp) =
        y (Fin.last q) := by simp
    have htop : Ideal.ofList (List.ofFn (Fin.init y)) • (⊤ : Submodule R R) =
        Ideal.ofList (List.ofFn (Fin.init y)) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [List.take_left, hlast, htop, isSMulRegular_quotient_iff_mem_of_smul_mem] at hstep
    intro r hr
    exact hstep r (by simpa [smul_eq_mul] using hr)

/-- Positive-degree homology exactness of `koszulD y` for a weakly regular sequence. -/
theorem koszulD_exact {R : Type*} [CommRing R] : ∀ {q : ℕ} {y : Fin q → R},
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn y) →
    ∀ (i : ℕ) (v : koszulIdx q (i + 1) → R), (koszulD y i).mulVec v = 0 →
      ∃ w : koszulIdx q (i + 2) → R, (koszulD y (i + 1)).mulVec w = v
  | 0, _, _, _, v, _ => ⟨Empty.elim, by ext a; exact Empty.elim a⟩
  | q + 1, y, hreg, i, v, hv => by
    obtain ⟨hprior, hx_reg⟩ := isWeaklyRegular_init_and_last hreg
    have ih := koszulD_exact hprior
    have hv_eq : v = Sum.elim (fun a => v (Sum.inl a)) (fun b => v (Sum.inr b)) := by
      ext z; cases z <;> rfl
    set a : koszulIdx q (i + 1) → R := fun t => v (Sum.inl t)
    set b : koszulIdx q i → R := fun t => v (Sum.inr t)
    rw [hv_eq] at hv ⊢
    have both : (koszulD (Fin.init y) i).mulVec a + y (Fin.last q) • b = 0 ∧
        ∃ c : koszulIdx q (i + 1) → R, (koszulD (Fin.init y) i).mulVec c = b := by
      cases i with
      | zero =>
        rw [koszulD_succ_d0_mulVec] at hv
        refine ⟨hv, ?_⟩
        have hxb : y (Fin.last q) * b () ∈ Ideal.ofList (List.ofFn (Fin.init y)) := by
          rw [koszulD_imD0]
          refine ⟨-a, ?_⟩
          have h0 := congrFun hv ()
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
          rw [Matrix.mulVec_neg, Pi.neg_apply]
          exact neg_eq_of_add_eq_zero_right h0
        obtain ⟨c, hc⟩ := (koszulD_imD0 (Fin.init y) (b ())).mp (hx_reg (b ()) hxb)
        exact ⟨c, by ext u; cases u; exact hc⟩
      | succ i =>
        rw [koszulD_succ_dSucc_mulVec] at hv
        have h1 : (koszulD (Fin.init y) (i + 1)).mulVec a + y (Fin.last q) • b = 0 := by
          ext r; exact congrFun hv (Sum.inl r)
        have h2 : (koszulD (Fin.init y) i).mulVec b = 0 := by
          ext r
          have hneg : -((koszulD (Fin.init y) i).mulVec b r) = 0 := congrFun hv (Sum.inr r)
          exact neg_eq_zero.mp hneg
        exact ⟨h1, ih i b h2⟩
    obtain ⟨heq, c, hc⟩ := both
    have hcyc : (koszulD (Fin.init y) i).mulVec (a + y (Fin.last q) • c) = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hc]
      exact heq
    obtain ⟨w, hw⟩ := ih i (a + y (Fin.last q) • c) hcyc
    refine ⟨Sum.elim w (-c), ?_⟩
    rw [koszulD_succ_dSucc_mulVec, hw, smul_neg, add_neg_cancel_right, Matrix.mulVec_neg, hc, neg_neg]

/-- Simultaneous cone induction proving:
(1) Dual Koszul exactness in every degree `j < q`,
(2) Top-degree coboundary image in degree `q` equals `Ideal.ofList (List.ofFn y)`. -/
theorem koszulD_dual_exact_and_top {R : Type*} [CommRing R] : ∀ {q : ℕ} {y : Fin q → R},
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn y) →
    (∀ (j : ℕ), j < q → ∀ (α : koszulIdx q j → R),
      Matrix.vecMul α (koszulD y j) = 0 →
        match j with
        | 0 => α = 0
        | j' + 1 => ∃ β : koszulIdx q j' → R, Matrix.vecMul β (koszulD y j') = α) ∧
    (∀ (α : koszulIdx q q → R),
      α (koszulTop q) ∈ Ideal.ofList (List.ofFn y) ↔
        match q with
        | 0 => α = 0
        | m + 1 => ∃ β : koszulIdx (m + 1) m → R, Matrix.vecMul β (koszulD y m) = α)
  | 0, y, _ => by
    refine ⟨fun j hj => by omega, fun α => ?_⟩
    have hnil : List.ofFn y = [] := List.ofFn_zero
    rw [hnil, Ideal.ofList_nil, Ideal.mem_bot]
    constructor
    · intro h; ext u; cases u; exact h
    · intro h; simp [h]
  | q + 1, y, hreg => by
    obtain ⟨hprior, hx_reg⟩ := isWeaklyRegular_init_and_last hreg
    obtain ⟨ih_exact, ih_top⟩ := koszulD_dual_exact_and_top hprior
    set x : R := y (Fin.last q)
    constructor
    · -- Part 1: exactness in degree `j < q + 1`
      intro j hj α hα
      cases j with
      | zero =>
        rw [koszulD_succ_d0_vecMul] at hα
        have h1 : Matrix.vecMul α (koszulD (Fin.init y) 0) = 0 := by
          ext c; exact congrFun hα (Sum.inl c)
        have h2 : x • α = 0 := by
          ext c; exact congrFun hα (Sum.inr c)
        cases q with
        | zero =>
          have hx0 : x * α () = 0 := by simpa [smul_eq_mul] using congrFun h2 ()
          have hmem : α () ∈ Ideal.ofList (List.ofFn (Fin.init y)) :=
            hx_reg (α ()) (by simp [hx0])
          rw [List.ofFn_zero, Ideal.ofList_nil, Ideal.mem_bot] at hmem
          ext u; cases u; exact hmem
        | succ m =>
          exact ih_exact 0 (by omega) α h1
      | succ j' =>
        set α₁ : koszulIdx q (j' + 1) → R := fun a => α (Sum.inl a)
        set α₂ : koszulIdx q j' → R := fun b => α (Sum.inr b)
        rw [koszulD_succ_dSucc_vecMul] at hα
        have h1 : Matrix.vecMul α₁ (koszulD (Fin.init y) (j' + 1)) = 0 := by
          ext c; exact congrFun hα (Sum.inl c)
        have h2 : x • α₁ - Matrix.vecMul α₂ (koszulD (Fin.init y) j') = 0 := by
          ext c; exact congrFun hα (Sum.inr c)
        have hxα₁ : x • α₁ = Matrix.vecMul α₂ (koszulD (Fin.init y) j') := sub_eq_zero.mp h2
        have hβ₁ : ∃ β₁ : koszulIdx q j' → R, Matrix.vecMul β₁ (koszulD (Fin.init y) j') = α₁ := by
          by_cases hlt : j' + 1 < q
          · exact ih_exact (j' + 1) hlt α₁ h1
          · have heq : q = j' + 1 := by omega
            subst heq
            have htop_x : (x • α₁) (koszulTop (j' + 1)) ∈ Ideal.ofList (List.ofFn (Fin.init y)) := by
              rw [ih_top]
              exact ⟨α₂, hxα₁.symm⟩
            have htop_α₁ : α₁ (koszulTop (j' + 1)) ∈ Ideal.ofList (List.ofFn (Fin.init y)) :=
              hx_reg _ (by simpa [smul_eq_mul] using htop_x)
            exact (ih_top α₁).mp htop_α₁
        obtain ⟨β₁, hβ₁_eq⟩ := hβ₁
        have hdiff : Matrix.vecMul (α₂ - x • β₁) (koszulD (Fin.init y) j') = 0 := by
          rw [Matrix.sub_vecMul, Matrix.smul_vecMul, hβ₁_eq, ← hxα₁, sub_self]
        cases j' with
        | zero =>
          have hqpos : 0 < q := by omega
          have hdiff0 : α₂ - x • β₁ = 0 := ih_exact 0 hqpos (α₂ - x • β₁) hdiff
          have hα₂_eq : α₂ = x • β₁ := sub_eq_zero.mp hdiff0
          refine ⟨β₁, ?_⟩
          rw [koszulD_succ_d0_vecMul, hβ₁_eq, ← hα₂_eq]
          ext z; cases z <;> rfl
        | succ j'' =>
          obtain ⟨β₂, hβ₂_eq⟩ := ih_exact (j'' + 1) (by omega) (α₂ - x • β₁) hdiff
          let β : koszulIdx (q + 1) (j'' + 1) → R := Sum.elim β₁ (-β₂)
          refine ⟨β, ?_⟩
          rw [koszulD_succ_dSucc_vecMul]
          ext z
          cases z with
          | inl z₁ => simpa [β, Sum.elim_inl] using congrFun hβ₁_eq z₁
          | inr z₂ =>
            have h2z := congrFun hβ₂_eq z₂
            simp only [β, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul] at h2z ⊢
            change x * β₁ z₂ - Matrix.vecMul (-β₂) (koszulD (Fin.init y) j'') z₂ = α (Sum.inr z₂)
            rw [Matrix.neg_vecMul, Pi.neg_apply, sub_neg_eq_add, h2z]
            change x * β₁ z₂ + (α (Sum.inr z₂) - x * β₁ z₂) = α (Sum.inr z₂)
            ring
    · -- Part 2: top-degree coboundary image in degree `q + 1`
      intro α
      rw [list_ofFn_succ_last, Ideal.ofList_append, Ideal.ofList_singleton, Submodule.mem_sup]
      have hemp : IsEmpty (koszulIdx q (q + 1)) := koszulIdx_isEmpty_gt q (q + 1) (by omega)
      have hsub : Subsingleton (koszulIdx q q) := koszulIdx_top_subsingleton q
      constructor
      · rintro ⟨r₁, hr₁, r₂, hr₂, hrsum⟩
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr₂
        cases q with
        | zero =>
          rw [List.ofFn_zero, Ideal.ofList_nil, Ideal.mem_bot] at hr₁
          subst hr₁
          rw [zero_add] at hrsum
          refine ⟨fun _ => c, ?_⟩
          rw [koszulD_succ_d0_vecMul]
          ext z
          cases z with
          | inl z₁ => exact (hemp.false z₁).elim
          | inr z₂ =>
            have hz : z₂ = () := hsub.elim z₂ ()
            subst hz
            simpa [koszulTop, smul_eq_mul, mul_comm] using hrsum
        | succ m =>
          set g₁ : koszulIdx (m + 1) (m + 1) → R := fun _ => r₁
          obtain ⟨β₂, hβ₂⟩ := (ih_top g₁).mp hr₁
          let β : koszulIdx (m + 2) (m + 1) → R := Sum.elim (fun _ => c) (-β₂)
          refine ⟨β, ?_⟩
          rw [koszulD_succ_dSucc_vecMul]
          ext z
          cases z with
          | inl z₁ => exact (hemp.false z₁).elim
          | inr z₂ =>
            have hz : z₂ = koszulTop (m + 1) := hsub.elim z₂ _
            subst hz
            simp only [β, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            change y (Fin.last (m + 1)) * c -
              Matrix.vecMul (-β₂) (koszulD (Fin.init y) m) (koszulTop (m + 1)) =
              α (Sum.inr (koszulTop (m + 1)))
            rw [Matrix.neg_vecMul, Pi.neg_apply, sub_neg_eq_add, hβ₂]
            change y (Fin.last (m + 1)) * c + r₁ = α (koszulTop (m + 1 + 1))
            rw [← hrsum]; ring
      · rintro ⟨β, hβ⟩
        cases q with
        | zero =>
          rw [koszulD_succ_d0_vecMul] at hβ
          have hval := congrFun hβ (Sum.inr ())
          simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hval
          exact ⟨0, Ideal.zero_mem _, x * β (), Ideal.mem_span_singleton.mpr ⟨_, rfl⟩,
            by simpa [x, koszulTop] using hval⟩
        | succ m =>
          set β₁ : koszulIdx (m + 1) (m + 1) → R := fun a => β (Sum.inl a)
          set β₂ : koszulIdx (m + 1) m → R := fun b => β (Sum.inr b)
          rw [koszulD_succ_dSucc_vecMul] at hβ
          have hval := congrFun hβ (Sum.inr (koszulTop (m + 1)))
          simp only [Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hval
          have hg_mem : (Matrix.vecMul (-β₂) (koszulD (Fin.init y) m)) (koszulTop (m + 1)) ∈
              Ideal.ofList (List.ofFn (Fin.init y)) := by
            rw [ih_top]
            exact ⟨-β₂, rfl⟩
          refine ⟨(Matrix.vecMul (-β₂) (koszulD (Fin.init y) m)) (koszulTop (m + 1)), hg_mem,
            x * β₁ (koszulTop (m + 1)), Ideal.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
          simp only [Matrix.neg_vecMul, Pi.neg_apply]
          change -(Matrix.vecMul β₂ (koszulD (Fin.init y) m) (koszulTop (m + 1))) +
              x * β₁ (koszulTop (m + 1)) = α (Sum.inr (koszulTop (m + 1)))
          rw [← hval]; ring

/-- Coordinate-power regular sequence: in `K[t₀, ..., t_{q-1}]`, `(X₀^{N₀}, ..., X_{q-1}^{N_{q-1}})`
is a weakly regular sequence for any exponents `N : Fin q → ℕ`. -/
theorem mvPolynomial_pow_X_isWeaklyRegular {K : Type*} [Field K] (q : ℕ) (N : Fin q → ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (Poly K q)
      (List.ofFn fun j : Fin q => (MvPolynomial.X j : Poly K q) ^ N j) := by
  classical
  have hmem_iff : ∀ (i : ℕ) (hi : i ≤ q) (g : Poly K q),
      g ∈ Ideal.ofList ((List.ofFn fun j : Fin q => (MvPolynomial.X j : Poly K q) ^ N j).take i) ↔
        ∀ m ∈ g.support, ∃ (j : Fin q), j.val < i ∧ N j ≤ m j := by
    intro i hi g
    constructor
    · intro hg
      have hspan : Ideal.ofList ((List.ofFn fun j : Fin q => (MvPolynomial.X j : Poly K q) ^ N j).take i) =
          Ideal.span { p | ∃ (j : Fin q), j.val < i ∧ p = (MvPolynomial.X j : Poly K q) ^ N j } := by
        rw [Ideal.ofList]
        congr 1
        ext p
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hp
          rw [List.mem_iff_getElem] at hp
          obtain ⟨k, hk, rfl⟩ := hp
          have hki : k < i := lt_of_lt_of_le hk (by simp [hi])
          have hkq : k < q := lt_of_lt_of_le hki hi
          exact ⟨⟨k, hkq⟩, hki, by simp⟩
        · rintro ⟨j, hj, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨j.val, by simp [hi, hj], by simp⟩
      rw [hspan] at hg
      refine Submodule.span_induction (p := fun p _ => ∀ m ∈ p.support, ∃ j : Fin q, j.val < i ∧ N j ≤ m j)
        ?_ ?_ ?_ ?_ hg
      · rintro p ⟨j, hj, rfl⟩ m hm
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial] at hm
        have h10 : (1 : K) ≠ 0 := one_ne_zero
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
      have hgen : (MvPolynomial.X j : Poly K q) ^ N j ∈
          Ideal.ofList ((List.ofFn fun j : Fin q => (MvPolynomial.X j : Poly K q) ^ N j).take i) := by
        apply Ideal.subset_span
        show (MvPolynomial.X j : Poly K q) ^ N j ∈
          (List.ofFn fun j : Fin q => (MvPolynomial.X j : Poly K q) ^ N j).take i
        rw [List.mem_iff_getElem]
        exact ⟨j.val, by simp [hi, hj], by simp⟩
      have hmon : MvPolynomial.monomial m (g.coeff m) =
          MvPolynomial.monomial (m - Finsupp.single j (N j)) (g.coeff m) *
            (MvPolynomial.X j : Poly K q) ^ N j := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        have hexp : m - Finsupp.single j (N j) + Finsupp.single j (N j) = m := by
          ext t
          by_cases ht : t = j
          · subst ht; simp [Nat.sub_add_cancel hNj]
          · simp [Finsupp.single_eq_of_ne ht]
        rw [hexp]
      rw [hmon]
      exact Ideal.mul_mem_left _ _ hgen
  constructor
  intro i hi
  simp only [List.length_ofFn] at hi
  have htop : Ideal.ofList ((List.ofFn fun j : Fin q => (MvPolynomial.X j : Poly K q) ^ N j).take i) •
      (⊤ : Submodule (Poly K q) (Poly K q)) =
      Ideal.ofList ((List.ofFn fun j : Fin q => (MvPolynomial.X j : Poly K q) ^ N j).take i) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [htop, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  simp only [List.getElem_ofFn, smul_eq_mul] at hf
  rw [hmem_iff i hi.le] at hf ⊢
  intro m hm
  set m' : Fin q →₀ ℕ := Finsupp.single ⟨i, hi⟩ (N ⟨i, hi⟩) + m
  have hm' : m' ∈ ((MvPolynomial.X ⟨i, hi⟩ : Poly K q) ^ N ⟨i, hi⟩ * f).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    have hle : Finsupp.single ⟨i, hi⟩ (N ⟨i, hi⟩) ≤ m' := le_self_add
    simp only [hle, ↓reduceIte, one_mul]
    dsimp [m']
    rw [add_tsub_cancel_left]
    exact hm
  obtain ⟨j, hj, hNj⟩ := hf m' hm'
  refine ⟨j, hj, ?_⟩
  have hne : j ≠ ⟨i, hi⟩ := by
    intro h; subst h; exact lt_irrefl _ hj
  simpa [m', Finsupp.single_eq_of_ne hne] using hNj

/-- Positive-degree shifts of the Koszul complex on `degF : Fin q → ℕ`. -/
def koszulShiftPos : ∀ {q : ℕ} (_degF : Fin q → ℕ) (i : ℕ), koszulPos q i → ℤ
  | 0, _, _ => Empty.elim
  | _ + 1, degF, i =>
    Sum.elim (koszulShiftPos (Fin.init degF) i)
      (fun a =>
        Nat.casesOn (motive := fun j => koszulIdx _ j → ℤ) i
          (fun _ => 0) (koszulShiftPos (Fin.init degF)) a + (degF (Fin.last _) : ℤ))

/-- Graded shifts of the Koszul complex on `degF : Fin q → ℕ`.
Both `koszulShift degF 0 = fun _ => 0` and
`koszulShift degF (i + 1) = Sum.elim (koszulShift (Fin.init degF) (i + 1)) (fun a => koszulShift (Fin.init degF) i a + degF (Fin.last _))`
hold definitionally (`rfl`) for all `q` and `i`. -/
abbrev koszulShift {q : ℕ} (degF : Fin q → ℕ) (i : ℕ) : koszulIdx q i → ℤ :=
  Nat.casesOn (motive := fun j => koszulIdx q j → ℤ) i (fun _ => 0) (koszulShiftPos degF)

lemma koszulD_homog {k : Type*} [Field k] {n : ℕ} : ∀ {q : ℕ}
    (f : Fin q → Poly k n) (degF : Fin q → ℕ) (_hhom : ∀ j, (f j).IsHomogeneous (degF j))
    (i : ℕ) (r : koszulIdx q i) (c : koszulIdx q (i + 1)),
    PolyHomogInt (koszulD f i r c) (koszulShift degF (i + 1) c - koszulShift degF i r + 0)
  | 0, _, _, _, _, _, c => Empty.elim c
  | q + 1, f, degF, _hhom, 0, r, c => by
    cases c with
    | inl c₁ =>
      exact koszulD_homog (Fin.init f) (Fin.init degF) (fun j => _hhom j.castSucc) 0 r c₁
    | inr c₂ =>
      change PolyHomogInt (f (Fin.last q)) (0 + (degF (Fin.last q) : ℤ) - 0 + 0)
      have heq : (0 : ℤ) + (degF (Fin.last q) : ℤ) - 0 + 0 = (degF (Fin.last q) : ℤ) := by ring
      rw [heq]
      exact polyHomogInt_of_isHomogeneous (_hhom (Fin.last q))
  | q + 1, f, degF, hhom, i + 1, r, c => by
    cases r with
    | inl r₁ =>
      cases c with
      | inl c₁ =>
        exact koszulD_homog (Fin.init f) (Fin.init degF) (fun j => hhom j.castSucc) (i + 1) r₁ c₁
      | inr c₂ =>
        simp only [koszulD, koszulShift, koszulShiftPos, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Sum.elim_inl, Sum.elim_inr]
        split_ifs with h
        · subst h
          have heq : koszulShiftPos (Fin.init degF) i r₁ + (degF (Fin.last q) : ℤ) -
              koszulShiftPos (Fin.init degF) i r₁ + 0 = (degF (Fin.last q) : ℤ) := by ring
          rw [heq]
          exact polyHomogInt_of_isHomogeneous (hhom (Fin.last q))
        · exact polyHomogInt_zero _
    | inr r₂ =>
      cases c with
      | inl c₁ =>
        simp only [koszulD, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact polyHomogInt_zero _
      | inr c₂ =>
        simp only [koszulD, koszulShift, koszulShiftPos, Matrix.fromBlocks_apply₂₂,
          Matrix.neg_apply, Sum.elim_inr]
        have heq : (koszulShiftPos (Fin.init degF) i c₂ + (degF (Fin.last q) : ℤ)) -
            (koszulShift (Fin.init degF) i r₂ + (degF (Fin.last q) : ℤ)) + 0 =
            koszulShift (Fin.init degF) (i + 1) c₂ - koszulShift (Fin.init degF) i r₂ + 0 := by
          ring
        rw [heq]
        exact polyHomogInt_neg
          (koszulD_homog (Fin.init f) (Fin.init degF) (fun j => hhom j.castSucc) i r₂ c₂)

lemma koszulShift_top : ∀ {q : ℕ} (degF : Fin q → ℕ),
    koszulShift degF q (koszulTop q) = ∑ j : Fin q, (degF j : ℤ)
  | 0, _ => by simp [koszulShift]
  | q + 1, degF => by
    change koszulShift (Fin.init degF) q (koszulTop q) + (degF (Fin.last q) : ℤ) =
      ∑ j : Fin (q + 1), (degF j : ℤ)
    rw [koszulShift_top (Fin.init degF), Fin.sum_univ_castSucc]
    rfl

/-- Graded Koszul resolution `IdealFreeRes` of `S / (f₁, ..., f_q)` for a homogeneous weakly
regular sequence `f : Fin q → Poly k n`. -/
def gradedKoszulIdealRes {k : Type*} [Field k] {n q : ℕ}
    (f : Fin q → Poly k n) (degF : Fin q → ℕ)
    (hhom : ∀ j, (f j).IsHomogeneous (degF j))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Poly k n) (List.ofFn f)) :
    IdealFreeRes k n (Ideal.ofList (List.ofFn f)) where
  term i := { Idx := koszulIdx q i, shift := koszulShift degF i }
  d := koszulD f
  d_homog := koszulD_homog f degF hhom
  d_sq := koszulD_sq f
  term_zero := rfl
  exact_pos := koszulD_exact hreg
  image_d0 := koszulD_imD0 f

lemma gradedKoszulIdealRes_isMinimal {k : Type*} [Field k] {n q : ℕ}
    (f : Fin q → Poly k n) (degF : Fin q → ℕ)
    (hdeg : ∀ j, 0 < degF j) (hhom : ∀ j, (f j).IsHomogeneous (degF j))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Poly k n) (List.ofFn f)) :
    (gradedKoszulIdealRes f degF hhom hreg).IsMinimal := by
  have aux : ∀ {m : ℕ} (g : Fin m → Poly k n) (dg : Fin m → ℕ),
      (∀ j, 0 < dg j) → (∀ j, (g j).IsHomogeneous (dg j)) →
      ∀ i r c, MvPolynomial.constantCoeff (koszulD g i r c) = 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ c; exact Empty.elim c
    | succ m ih =>
      intro g dg hdg hg i r c
      have hlast : MvPolynomial.constantCoeff (g (Fin.last m)) = 0 :=
        constantCoeff_eq_zero_of_isHomogeneous_pos (hg (Fin.last m)) (hdg (Fin.last m))
      cases i with
      | zero =>
        cases c with
        | inl c₁ => exact ih (Fin.init g) (Fin.init dg) (fun j => hdg j.castSucc) (fun j => hg j.castSucc) 0 r c₁
        | inr c₂ =>
          simp only [koszulD]
          exact hlast
      | succ i =>
        cases r with
        | inl r₁ =>
          cases c with
          | inl c₁ => exact ih (Fin.init g) (Fin.init dg) (fun j => hdg j.castSucc) (fun j => hg j.castSucc) (i + 1) r₁ c₁
          | inr c₂ =>
            simp only [koszulD, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply,
              smul_eq_mul, mul_ite, mul_one, mul_zero]
            split_ifs <;> simp [hlast]
        | inr r₂ =>
          cases c with
          | inl c₁ => simp [koszulD]
          | inr c₂ =>
            simp only [koszulD, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, map_neg]
            rw [ih (Fin.init g) (Fin.init dg) (fun j => hdg j.castSucc) (fun j => hg j.castSucc) i r₂ c₂, neg_zero]
  exact aux f degF hdeg hhom

lemma gradedKoszulIdealRes_hasLength {k : Type*} [Field k] {n q : ℕ}
    (f : Fin q → Poly k n) (degF : Fin q → ℕ)
    (hhom : ∀ j, (f j).IsHomogeneous (degF j))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Poly k n) (List.ofFn f)) :
    (gradedKoszulIdealRes f degF hhom hreg).HasLength q := by
  refine ⟨?_, ?_⟩
  · unfold GradedFreeMod.rank
    exact Fintype.card_pos_iff.mpr ⟨koszulTop q⟩
  · intro i hi
    unfold GradedFreeMod.rank
    exact Fintype.card_eq_zero_iff.mpr (koszulIdx_isEmpty_gt q i hi)

lemma gradedKoszulIdealRes_maxShiftAt_top {k : Type*} [Field k] {n q : ℕ}
    (f : Fin q → Poly k n) (degF : Fin q → ℕ)
    (hhom : ∀ j, (f j).IsHomogeneous (degF j))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Poly k n) (List.ofFn f)) :
    (gradedKoszulIdealRes f degF hhom hreg).maxShiftAt q =
      WithBot.some (∑ j : Fin q, (degF j : ℤ)) := by
  have hsub : Subsingleton ((gradedKoszulIdealRes f degF hhom hreg).term q).Idx :=
    koszulIdx_top_subsingleton q
  unfold GradedFreeComplex.maxShiftAt GradedFreeMod.maxShift
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    have ha : a = koszulTop q := hsub.elim a (koszulTop q)
    rw [ha]
    exact le_of_eq (congrArg (WithBot.some : ℤ → WithBot ℤ) (koszulShift_top degF))
  · exact le_trans
      (le_of_eq (congrArg (WithBot.some : ℤ → WithBot ℤ) (koszulShift_top degF)).symm)
      (Finset.le_sup (f := fun a => (((gradedKoszulIdealRes f degF hhom hreg).term q).shift a : WithBot ℤ))
        (Finset.mem_univ (koszulTop q)))

end McCulloughShift
