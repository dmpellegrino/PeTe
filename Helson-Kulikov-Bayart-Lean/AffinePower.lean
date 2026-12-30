import DiskMap

noncomputable section
namespace Helson
open scoped ComplexConjugate

theorem affine_power_le (A B : ℂ) (hb : ‖B‖ ≤ ‖A‖) {a : ℝ} (ha : 0 < a) :
    ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball 0 1) ∧ ‖A‖^a ≤ ‖G 0‖ ∧
      ∀ u : ℂ, ‖u‖ = 1 → ‖G u‖ = ‖A + B*u‖^a := by
  by_cases hA : A = 0
  · have hB : B = 0 := norm_le_zero_iff.mp (by simpa [hA] using hb)
    refine ⟨fun _ => 0, diffContOnCl_const, ?_, ?_⟩ <;> simp [hA, hB, Real.zero_rpow ha.ne']
  have hq : ‖B/A‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ hb (norm_nonneg _)
  let f : ℂ → ℂ := fun u => 1 + B/A*u
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hr (u : ℂ) : 1 - ‖u‖ ≤ (f u).re := by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (B/A*u))).1
    rw [norm_mul] at h1
    rw [show (f u).re = 1 + (B/A*u).re by simp [f]]
    linarith [mul_le_of_le_one_left (norm_nonneg u) hq]
  refine ⟨fun u => A^(a:ℂ) * (f u)^(a:ℂ), ⟨?_, ?_⟩, ?_, ?_⟩
  · apply (differentiableOn_const _).mul
    apply hf.differentiableOn.cpow_const
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact Or.inl (by linarith [hr u])
  · apply continuousOn_const.mul
    intro u hu
    rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right] at hu
    have h := Complex.continuousAt_cpow_const_of_re_pos
      (z := f u) (w := (a:ℂ)) (Or.inl (by linarith [hr u])) (by simpa)
    exact (h.comp (hf u).continuousAt).continuousWithinAt
  · simp [f, Complex.norm_cpow_real]
  · intro u _
    have he : A + B*u = A * f u := by unfold f; field_simp
    rw [he, norm_mul, norm_mul, Complex.norm_cpow_real, Complex.norm_cpow_real,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-- Reflect a zero inside the unit disk without changing the boundary modulus. -/
theorem affine_power (A B : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball 0 1) ∧ ‖A‖^a ≤ ‖G 0‖ ∧
      ∀ u : ℂ, ‖u‖ = 1 → ‖G u‖ = ‖A + B*u‖^a := by
  rcases le_total ‖B‖ ‖A‖ with hb|hb
  · exact affine_power_le A B hb ha
  obtain ⟨G,hg,h0,he⟩ := affine_power_le (conj B) (conj A) (by simpa using hb) ha
  rw [RCLike.norm_conj] at h0
  refine ⟨G, hg, (Real.rpow_le_rpow (norm_nonneg _) hb ha.le).trans h0, ?_⟩
  intro u hu
  have heq : conj B + conj A*u = conj (A+B*u)*u := by
    rw [map_add, map_mul, add_mul, mul_assoc, Complex.conj_mul', hu]
    simp [add_comm]
  rw [he u hu, heq, norm_mul, hu, mul_one, RCLike.norm_conj]

#print axioms affine_power_le
#print axioms affine_power
end Helson
