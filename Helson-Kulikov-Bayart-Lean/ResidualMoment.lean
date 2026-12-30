import DepthCost
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem vector_bdd (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ᵐ y ∂bergmanLaw n p, ‖polyVector hp hk P y‖^2 ≤ C := by
  obtain ⟨C,h⟩ := joint_bdd hp (polynomial_cont hk P)
  refine ⟨C,?_⟩
  filter_upwards [h,(mazur_mem hp hk P).coeFn_toLp] with y hy he
  unfold polyVector
  rw [he,mazurPoly,mazur_norm_sq hk]
  exact hy

namespace ClockData
variable (a : ClockData n p)

theorem residual_moment (hp : 1 < p) (G : DiskHilbert (n+1) p)
    (i : Fin (n+1)) (hw : ‖a.w i‖ < 1)
    {C M : ℝ} (hg : ∀ᵐ y ∂bergmanLaw (n+1) p, ‖G y‖^2 ≤ C)
    (hb : ∀ᵐ z ∂bergman p, ‖a.B i z‖ ≤ M) :
    Integrable (a.remainderCost hp G i) (bergmanLaw (n+1) p) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have h := shifted_integrable hp hw
  have hx := ((bergman_coordinate hp i).integrable_comp h.aestronglyMeasurable).mpr h
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.memLp (a.u i)).aestronglyMeasurable).mp
    (Lp.memLp (a.u i))
  have ht := h.mul_prod hu
  have hy := ((extract_preserving hp i).integrable_comp ht.aestronglyMeasurable).mpr ht
  have mw : Measurable (a.weight hp G i) :=
    Measurable.ite ((a.exc_meas i).preimage (measurable_pi_apply i)) measurable_const
      ((Lp.stronglyMeasurable (a.residual hp G i)).measurable.norm.pow_const 2)
  apply ((hx.mul_const (2*C)).add (hy.mul_const (2*M^2))).mono'
    (((shifted_meas _).comp (measurable_pi_apply i)).mul mw).aestronglyMeasurable
  filter_upwards [hg,(bergman_coordinate hp i).quasiMeasurePreserving.ae hb,
    Lp.coeFn_sub G (coordSlice hp i (a.B i) (a.u i)),coord_ae hp i (a.B i) (a.u i)]
      with y gy by' he hs
  let v := a.u i (y ∘ i.succAbove)
  have h1 : a.weight hp G i y ≤ 2*C + 2*M^2*‖v‖^2 := by
    have hc := (sq_nonneg _).trans gy
    unfold weight
    split
    · positivity
    unfold residual
    rw [he,Pi.sub_apply,hs]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [norm_mul]
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) by' 2) (sq_nonneg ‖v‖)
    change (‖G y‖ + ‖a.B i (y i)‖ * ‖v‖)^2 ≤ _
    nlinarith only [hm,gy,sq_nonneg (‖G y‖ - ‖a.B i (y i)‖ * ‖v‖)]
  let D := shiftedDepth (a.w i) (y i)
  change ‖D * a.weight hp G i y‖ ≤ D * (2*C) + D * ‖v‖^2 * (2*M^2)
  have hd : 0 ≤ D := shifted_pos _ _
  rw [Real.norm_of_nonneg (mul_nonneg hd (show 0 ≤ a.weight hp G i y by
    unfold weight; split <;> positivity))]
  exact (mul_le_mul_of_nonneg_left h1 hd).trans_eq (by ring)

#print axioms residual_moment
end ClockData
end Helson
