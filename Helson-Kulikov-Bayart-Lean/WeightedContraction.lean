import BergmanCoordinate
noncomputable section
namespace Helson
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure ShortSym (A : H →L[ℝ] H) : Prop where
  sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫
  short : ∀ x, ‖A x‖ ≤ ‖x‖

structure FirmSym (A : H →L[ℝ] H) : Prop extends ShortSym A where
  firm : ∀ x, ‖A x‖^2 ≤ ⟪x,A x⟫

variable {A B : H →L[ℝ] H}

theorem ShortSym.square (ha : ShortSym A) : ShortSym (A*A) := by
  constructor
  · intro x y
    change ⟪A (A x),y⟫ = ⟪x,A (A y)⟫
    rw [ha.sym,ha.sym]
  · intro x
    exact (ha.short (A x)).trans (ha.short x)

theorem ShortSym.weighted (ha : ShortSym A) (hb : ∀ x, 0 ≤ ⟪x,B x⟫)
    (hc : Commute A B) (x : H) : ⟪A x,B x⟫ ≤ ⟪x,B x⟫ := by
  have bound (n : ℕ) (C : H →L[ℝ] H) (hs : ShortSym C) (hm : Commute C B) :
      2^n * (⟪C x,B x⟫ - ⟪x,B x⟫) ≤ ‖x‖ * ‖B x‖ := by
    induction n generalizing C with
    | zero =>
      rw [pow_zero,one_mul]
      exact (sub_le_self _ (hb x)).trans (((le_abs_self _).trans
        (abs_real_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_right (hs.short x) (norm_nonneg _)))
    | succ n ih =>
      have h := hb (x-C x)
      have e : B (C x) = C (B x) := DFunLike.congr_fun hm.eq.symm x
      rw [map_sub,e,inner_sub_left,inner_sub_right,inner_sub_right,
        ← hs.sym x,← hs.sym (C x)] at h
      have t := ih (C*C) hs.square (hm.mul_left hm)
      change 2^n * (⟪C (C x),B x⟫ - ⟪x,B x⟫) ≤ _ at t
      rw [pow_succ]
      linarith [mul_nonneg (show (0:ℝ) ≤ 2^n by positivity) h]
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖x‖ * ‖B x‖ / (⟪A x,B x⟫ - ⟪x,B x⟫))
    (show (1:ℝ) < 2 by norm_num)
  exact (not_lt_of_ge (bound n A ha hc)) ((div_lt_iff₀ (sub_pos.mpr h)).mp hn)

theorem FirmSym.positive (ha : FirmSym A) (x : H) : 0 ≤ ⟪x,A x⟫ :=
  (sq_nonneg _).trans (ha.firm x)

theorem FirmSym.compl (ha : FirmSym A) : ShortSym (1-A) := by
  constructor
  · intro x y
    change ⟪x-A x,y⟫ = ⟪x,y-A y⟫
    rw [inner_sub_left,inner_sub_right,ha.sym]
  · intro x
    change ‖x-A x‖ ≤ ‖x‖
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real]
    linarith [ha.firm x,ha.positive x]

theorem FirmSym.mul (ha : FirmSym A) (hb : FirmSym B) (hc : Commute A B) :
    FirmSym (A*B) := by
  have e (x) : A (B x) = B (A x) := DFunLike.congr_fun hc.eq x
  refine ⟨⟨?_,fun x => (ha.short (B x)).trans (hb.short x)⟩,?_⟩
  · intro x y
    change ⟪A (B x),y⟫ = ⟪x,A (B y)⟫
    rw [ha.sym,hb.sym,e y]
  · intro x
    have hp (y) : 0 ≤ ⟪y,(B-B*B) y⟫ := by
      change 0 ≤ ⟪y,B y-B (B y)⟫
      rw [inner_sub_right,← hb.sym y (B y),real_inner_self_eq_norm_sq]
      exact sub_nonneg.mpr (hb.firm y)
    have ht := ha.compl.weighted hp ((Commute.one_left _).sub_left
      (hc.sub_right (hc.mul_right hc))) x
    change ⟪x-A x,B x-B (B x)⟫ ≤ ⟪x,B x-B (B x)⟫ at ht
    rw [inner_sub_left,inner_sub_right (A x),← hb.sym (A x) (B x),← e x,ha.sym x (B x),
      real_inner_comm (B x) (A (B x))] at ht
    change ‖A (B x)‖^2 ≤ ⟪x,A (B x)⟫
    linarith [ha.firm (B x)]

#print axioms FirmSym.mul
end Helson
