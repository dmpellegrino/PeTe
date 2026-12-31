import CyclicBH_V09

namespace CyclicBH
open Finset

/-- Only the zero symbol may appear repeatedly in a block-affine index. -/
def DummyOnly {X A : Type*} [Zero A] (f : X → A) : Prop :=
  Function.Injective (fun x : {x // f x ≠ 0} => f x.val)

noncomputable def dummyOrbit {X A : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
    (f : X → A) : Finset (X → A) := univ.image fun π : Equiv.Perm X => f ∘ π

noncomputable def dummyPlace {X A : Type*} [Zero A] (f : X → A)
    (e : {x // f x ≠ 0} ↪ X) (x : X) : A :=
  open Classical in
  if h : ∃ t, e t = x then f (Classical.choose h).val else 0

lemma dummyPlace_apply {X A : Type*} [Zero A] (f : X → A)
    (e : {x // f x ≠ 0} ↪ X) (t : {x // f x ≠ 0}) :
    dummyPlace f e (e t) = f t.val := by
  classical
  unfold dummyPlace
  rw [dif_pos ⟨t,rfl⟩]
  have h := e.injective (Classical.choose_spec (show ∃ u, e u = e t from ⟨t,rfl⟩))
  rw [h]

lemma dummyPlace_injective {X A : Type*} [Zero A] (f : X → A) (hf : DummyOnly f) :
    Function.Injective (dummyPlace f) := by
  classical
  intro e g h
  ext t
  have he := congrFun h (e t)
  rw [dummyPlace_apply] at he
  unfold dummyPlace at he
  split_ifs at he with hx
  · have hu := Classical.choose_spec hx
    have ht : t = Classical.choose hx := hf he
    rw [← ht] at hu
    exact hu.symm
  · exact (t.property he).elim

lemma dummyPlace_perm {X A : Type*} [Fintype X] [Zero A] (f : X → A)
    (e : {x // f x ≠ 0} ↪ X) :
    ∃ π : Equiv.Perm X, dummyPlace f e = f ∘ π := by
  classical
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun t : {x // f x ≠ 0} => t.val) e Subtype.val_injective e.injective
  refine ⟨π.symm, ?_⟩
  funext x
  by_cases hx : f (π.symm x) = 0
  · unfold dummyPlace
    rw [dif_neg]
    · exact hx.symm
    · rintro ⟨t,ht⟩
      have h : π t.val = x := (hπ t).trans ht
      have h' : t.val = π.symm x := by rw [← h, Equiv.symm_apply_apply]
      exact t.property (h'.trans rfl ▸ hx)
  · let t : {x // f x ≠ 0} := ⟨π.symm x,hx⟩
    have h : e t = x := by rw [← hπ t]; exact π.apply_symm_apply x
    rw [← h, dummyPlace_apply, h]
    rfl

lemma dummyOrbit_image {X A : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
    [Zero A] (f : X → A) :
    dummyOrbit f = univ.image (dummyPlace f) := by
  classical
  ext g
  simp only [dummyOrbit, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨π,rfl⟩
    let e : {x // f x ≠ 0} ↪ X :=
      ⟨fun t => π.symm t.val, π.symm.injective.comp Subtype.val_injective⟩
    refine ⟨e, ?_⟩
    funext x
    by_cases hx : f (π x) = 0
    · unfold dummyPlace
      rw [dif_neg]
      · exact hx.symm
      · rintro ⟨t,ht⟩
        have he : π.symm t.val = x := ht
        have h : t.val = π x := by rw [← he, π.apply_symm_apply]
        exact t.property (by rw [h]; exact hx)
    · let t : {x // f x ≠ 0} := ⟨π x,hx⟩
      have h : e t = x := π.symm_apply_apply x
      rw [← h, dummyPlace_apply, h]
      rfl
  · rintro ⟨e,rfl⟩
    obtain ⟨π,hπ⟩ := dummyPlace_perm f e
    exact ⟨π,hπ.symm⟩

/-- Actual cardinality of the orbit: the factorial denominator is precisely
the number of repeated dummy entries, not an arbitrary multiplicity. -/
theorem dummyOrbit_card {X A : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
    [Zero A] (f : X → A) (hf : DummyOnly f) :
    ((dummyOrbit f).card : ℝ) =
      ((Fintype.card X).factorial : ℝ) / (Fintype.card {x // f x = 0}).factorial := by
  classical
  rw [dummyOrbit_image, card_image_of_injective _ (dummyPlace_injective f hf), card_univ,
    Fintype.card_embedding_eq, Fintype.card_subtype_compl (fun x => f x = 0)]
  have hz : Fintype.card {x // f x = 0} ≤ Fintype.card X :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have H := Nat.factorial_mul_descFactorial (Nat.sub_le (Fintype.card X)
    (Fintype.card {x // f x = 0}))
  rw [Nat.sub_sub_self hz] at H
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm]
  exact_mod_cast H

noncomputable def dummyOrbitFactor (r z : ℕ) : ℝ := (r.factorial : ℝ) / z.factorial

theorem dummyOrbitRatio (m n z w : ℕ) :
    dummyOrbitFactor (m+n) (z+w) /
      (dummyOrbitFactor m z * dummyOrbitFactor n w) =
      ((m+n).choose m : ℝ) / (z+w).choose z := by
  have h1 : ((m+n).choose m : ℝ) * (m.factorial : ℝ) * n.factorial =
      (m+n).factorial := by
    have H := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    rw [Nat.add_sub_cancel_left] at H
    exact_mod_cast H
  have h2 : ((z+w).choose z : ℝ) * (z.factorial : ℝ) * w.factorial =
      (z+w).factorial := by
    have H := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right z w)
    rw [Nat.add_sub_cancel_left] at H
    exact_mod_cast H
  have hc : 0 < ((z+w).choose z : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right z w)
  unfold dummyOrbitFactor
  rw [← h1, ← h2]
  field_simp

theorem dummyOrbitRatio_le (m n z w : ℕ) :
    dummyOrbitFactor (m+n) (z+w) /
      (dummyOrbitFactor m z * dummyOrbitFactor n w) ≤ ((m+n).choose m : ℝ) := by
  rw [dummyOrbitRatio]
  have h : 1 ≤ ((z+w).choose z : ℝ) := by
    exact_mod_cast (show 1 ≤ (z+w).choose z from Nat.choose_pos (Nat.le_add_right z w))
  exact div_le_self (by positivity) h

/-- The complex coefficient inequality (3.37), for the factorial normalization
of the dummy-only orbits. -/
theorem dummyMixedCoefficient (m n z w : ℕ) (a : ℂ) :
    ‖a‖ ≤ ((m+n).choose m : ℝ) *
      ‖((dummyOrbitFactor m z * dummyOrbitFactor n w /
         dummyOrbitFactor (m+n) (z+w) : ℝ) : ℂ) * a‖ := by
  have hA : 0 < dummyOrbitFactor (m+n) (z+w) := by unfold dummyOrbitFactor; positivity
  have hB : 0 < dummyOrbitFactor m z * dummyOrbitFactor n w := by unfold dummyOrbitFactor; positivity
  have hratio := dummyOrbitRatio_le m n z w
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB.le hA.le)]
  calc
    ‖a‖ = ((dummyOrbitFactor (m+n) (z+w) /
      (dummyOrbitFactor m z * dummyOrbitFactor n w)) *
      (dummyOrbitFactor m z * dummyOrbitFactor n w /
        dummyOrbitFactor (m+n) (z+w))) * ‖a‖ := by
      rw [div_mul_div_comm, mul_comm (dummyOrbitFactor (m+n) (z+w))
        (dummyOrbitFactor m z * dummyOrbitFactor n w),
        div_self (mul_ne_zero hB.ne' hA.ne'), one_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hratio (mul_nonneg (div_nonneg hB.le hA.le) (norm_nonneg _))

/-- The dummy-only condition on the combined block implies the condition
on each of its restrictions. -/
theorem DummyOnly.sum_restrict {X Y A : Type*} [Zero A] (f : X → A) (g : Y → A)
    (h : DummyOnly (Sum.elim f g)) : DummyOnly f ∧ DummyOnly g := by
  constructor
  · intro x y he
    have H : (⟨Sum.inl x.val,x.property⟩ : {z // Sum.elim f g z ≠ 0}) =
        ⟨Sum.inl y.val,y.property⟩ := h he
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val H))
  · intro x y he
    have H : (⟨Sum.inr x.val,x.property⟩ : {z // Sum.elim f g z ≠ 0}) =
        ⟨Sum.inr y.val,y.property⟩ := h he
    exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val H))

lemma dummyCount_sum {X Y A : Type*} [Fintype X] [Fintype Y] [DecidableEq A] [Zero A]
    (f : X → A) (g : Y → A) :
    Fintype.card {z // Sum.elim f g z = 0} =
      Fintype.card {x // f x = 0} + Fintype.card {y // g y = 0} := by
  let e : {z // Sum.elim f g z = 0} ≃
      ({x // f x = 0} ⊕ {y // g y = 0}) :=
    { toFun := fun z => match z with
        | ⟨Sum.inl x,h⟩ => Sum.inl ⟨x,h⟩
        | ⟨Sum.inr y,h⟩ => Sum.inr ⟨y,h⟩
      invFun := fun z => match z with
        | Sum.inl ⟨x,h⟩ => ⟨Sum.inl x,h⟩
        | Sum.inr ⟨y,h⟩ => ⟨Sum.inr y,h⟩
      left_inv := fun ⟨z,h⟩ => by cases z <;> rfl
      right_inv := fun z => by cases z <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

/-- Equation (3.34), with actual orbit cardinalities of the two blocks. -/
theorem dummyOrbitActualRatio {X Y A : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Zero A]
    (f : X → A) (g : Y → A) (h : DummyOnly (Sum.elim f g)) :
    ((dummyOrbit (Sum.elim f g)).card : ℝ) /
      ((dummyOrbit f).card * (dummyOrbit g).card) =
      ((Fintype.card X + Fintype.card Y).choose (Fintype.card X) : ℝ) /
        (Fintype.card {x // f x = 0} + Fintype.card {y // g y = 0}).choose
          (Fintype.card {x // f x = 0}) := by
  obtain ⟨hf,hg⟩ := DummyOnly.sum_restrict f g h
  rw [dummyOrbit_card _ h, dummyOrbit_card _ hf, dummyOrbit_card _ hg,
    Fintype.card_sum, dummyCount_sum]
  exact dummyOrbitRatio _ _ _ _

/-- Equation (3.37) for concatenated block indices and actual orbit sizes. -/
theorem dummyOrbitActualMixedCoefficient {X Y A : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Zero A]
    (f : X → A) (g : Y → A) (h : DummyOnly (Sum.elim f g)) (a : ℂ) :
    ‖a‖ ≤ ((Fintype.card X + Fintype.card Y).choose (Fintype.card X) : ℝ) *
      ‖((((dummyOrbit f).card : ℝ) * (dummyOrbit g).card /
          (dummyOrbit (Sum.elim f g)).card : ℝ) : ℂ) * a‖ := by
  obtain ⟨hf,hg⟩ := DummyOnly.sum_restrict f g h
  rw [dummyOrbit_card _ h, dummyOrbit_card _ hf, dummyOrbit_card _ hg,
    Fintype.card_sum, dummyCount_sum]
  exact dummyMixedCoefficient _ _ _ _ a

end CyclicBH
#print axioms CyclicBH.dummyPlace_apply
#print axioms CyclicBH.dummyPlace_injective
#print axioms CyclicBH.dummyPlace_perm
#print axioms CyclicBH.dummyOrbit_image
#print axioms CyclicBH.dummyOrbit_card
#print axioms CyclicBH.dummyOrbitRatio
#print axioms CyclicBH.dummyOrbitRatio_le
#print axioms CyclicBH.dummyMixedCoefficient

#print axioms CyclicBH.DummyOnly.sum_restrict
#print axioms CyclicBH.dummyCount_sum
#print axioms CyclicBH.dummyOrbitActualRatio
#print axioms CyclicBH.dummyOrbitActualMixedCoefficient
