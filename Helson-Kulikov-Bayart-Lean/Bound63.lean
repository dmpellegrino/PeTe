import PathCont63
noncomputable section
namespace Helson
open MvPolynomial Real Set
variable {n : ℕ} {r : ℝ}

theorem path_bound63 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) {a c : ℝ} (ha : 1 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc a c, ∀ y : Fin n → ℂ, ‖y‖ ≤ 1 →
      let Q := path63 r P t
      let q := polynomialDensity (r*t) Q y
      q ≤ M ∧ ‖q*Real.log q‖ ≤ M ∧
        ‖(powerDual (r*t) (eval y Q) * eval y (weightedOp62 t Q)).re‖ ≤ M := by
  let K := Icc a c ×ˢ Metric.closedBall (0 : Fin n → ℂ) 1
  have k : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have sub : K ⊆ Ioi (1:ℝ) ×ˢ (univ : Set (Fin n → ℂ)) :=
    fun _ hx => ⟨ha.trans_le hx.1.1,mem_univ _⟩
  have ht (t : ℝ) (h : a ≤ t) : 1 < r*t :=
    one_lt_mul_of_le_of_lt hr (ha.trans_le h)
  let F := fun z : ℝ × (Fin n → ℂ) => eval z.2 (path63 r P z.1)
  let W := fun z : ℝ × (Fin n → ℂ) => eval z.2 (weightedOp62 z.1 (path63 r P z.1))
  have cf : ContinuousOn F K := (pathCont63 hr P).mono sub
  have cw : ContinuousOn W K := (weightedCont63 hr P).mono sub
  have cr : ContinuousOn (fun z : ℝ × (Fin n → ℂ) => r*z.1) K := by fun_prop
  have cq := cf.norm.rpow cr (fun z hz => Or.inr (zero_lt_one.trans (ht z.1 hz.1.1)))
  have cd := cf.norm.rpow (cr.sub continuousOn_const)
    (fun z hz => Or.inr (sub_pos.mpr (ht z.1 hz.1.1)))
  obtain ⟨A,hA⟩ := k.bddAbove_image cq
  obtain ⟨B,hB⟩ := k.bddAbove_image (Real.continuous_mul_log.comp_continuousOn cq).norm
  obtain ⟨D,hD⟩ := k.bddAbove_image (cd.mul cw.norm)
  refine ⟨max 1 (max A (max B D)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro t ht' y hy Q q
  have hz : (t,y) ∈ K := ⟨ht',by simpa [Metric.mem_closedBall] using hy⟩
  have a1 : q ≤ A := hA ⟨(t,y),hz,rfl⟩
  have a2 : ‖q*log q‖ ≤ B := hB ⟨(t,y),hz,rfl⟩
  refine ⟨a1.trans ((le_max_left _ _).trans (le_max_right _ _)),
    a2.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),?_⟩
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,powerDual_norm (ht t ht'.1)]
  have a3 : ‖eval y Q‖^(r*t-1) * ‖eval y (weightedOp62 t Q)‖ ≤ D := hD ⟨(t,y),hz,rfl⟩
  exact a3.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

#print axioms path_bound63
end Helson
