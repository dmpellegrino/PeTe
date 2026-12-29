import NetTailC
namespace TypicalBH
open MeasureTheory Real Radial
theorem linearTailC {n : ℕ} (Λ : Finset (Fin n → ℕ)) (b : ↥Λ → ℂ)
    {σ t : ℝ} (hs : 0 < σ) (ht : 0 ≤ t) (hv : ∑ i, ‖b i‖^2 ≤ σ^2) :
    (gaussian (Coeff Λ)).real {a | σ*t < ‖∑ i, a i * b i‖} ≤ exp (-(t^2)) := by
  let r := √(∑ i, ‖b i‖^2)
  have hr : r^2 = ∑ i, ‖b i‖^2 := Real.sq_sqrt (by positivity)
  have hu : r ≤ σ := le_of_sq_le_sq (hr.le.trans hv) hs.le
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr0.eq_or_lt with hz | hp
  · have hb (i : ↥Λ) : b i = 0 := by
      have h := Finset.single_le_sum (f := fun j => ‖b j‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← hr, ← hz] at h
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (b i)])
    simp [hb, not_lt.mpr (mul_nonneg hs.le ht), (exp_pos _).le]
  let c := fun i => b i / (r : ℂ)
  have hc : ∑ i, ‖c i‖^2 = 1 := by
    simp only [c, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      div_pow, ← Finset.sum_div, ← hr]
    exact div_self (by positivity)
  have law := unitLawC Λ c hc
  have hm : Measurable (fun a : Coeff Λ => ∑ i, a i * c i) := by fun_prop
  have he := planarTailC ht
  rw [measureReal_def, ← law, Measure.map_apply hm (measurableSet_lt measurable_const measurable_norm)] at he
  refine (measureReal_mono (μ := gaussian (Coeff Λ)) ?_).trans_eq he
  intro a ha
  change t < ‖∑ i, a i * c i‖
  simp only [c, ← mul_div_assoc, ← Finset.sum_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp, lt_div_iff₀ hp]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hu ht).trans_lt ha

theorem incrementTail {d : ℕ} (m : ℕ) (θ φ : BoxC d) {σ t : ℝ}
    (hs : 0 < σ) (ht : 0 ≤ t)
    (hv : (∫ a : Coeff (full m (d+1)), ‖boxField θ a - boxField φ a‖^2
      ∂gaussian (Coeff (full m (d+1)))) ≤ σ^2) :
    (gaussian (Coeff (full m (d+1)))).real {a | σ*t < ‖boxField θ a - boxField φ a‖} ≤
      exp (-(t^2)) := by
  simp only [boxField, fieldC, ← Finset.sum_sub_distrib, ← mul_sub] at hv ⊢
  rw [linearIsoC] at hv
  exact linearTailC _ _ hs ht hv

#print axioms linearTailC
#print axioms incrementTail
end TypicalBH

