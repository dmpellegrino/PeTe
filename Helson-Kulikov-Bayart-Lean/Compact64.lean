import Endpoint63
noncomputable section
namespace Helson
open Real MeasureTheory MvPolynomial Set Metric
variable {n : ℕ} {r p : ℝ}
theorem pathWeight64 (hr : 1 ≤ r) (hp : 1 ≤ p) (a : Fin n →₀ ℕ) :
    HasDerivAt (fun t => pathWeight63 r t a) (pathWeight63 r p a * pathRate63 r a p) p := by
  have hr0 : 0 < r := by linarith
  have c : Continuous (fun t : ℝ => 2*r*t^2) := by fun_prop
  have h : ContinuousOn (pathRate63 r a) (Ioi 0) :=
    (ell_cont63 a).continuousOn.div c.continuousOn (by
      intro x hx
      have hx0 : 0 < x := hx
      positivity)
  have hi : IntervalIntegrable (pathRate63 r a) volume 1 p :=
    ContinuousOn.intervalIntegrable_of_Icc hp
      (h.mono (fun _ hx => lt_of_lt_of_le zero_lt_one hx.1))
  have hm : Measurable (pathRate63 r a) := (ell_cont63 a).measurable.div c.measurable
  exact (intervalIntegral.integral_hasDerivAt_right hi
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (h.continuousAt (Ioi_mem_nhds (zero_lt_one.trans_le hp)))).exp

theorem pathTerm64 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) (a : Fin n →₀ ℕ) :
    ContinuousOn (fun z : ℝ × (Fin n → ℂ) =>
      (pathWeight63 r z.1 a : ℂ) * eval z.2 (monomial a (coeff a P)))
      (Ici (1:ℝ) ×ˢ (univ : Set (Fin n → ℂ))) := by
  intro z hz
  have h := (pathWeight64 hr (show 1 ≤ z.1 from hz.1) a).ofReal_comp.continuousAt
  exact ((h.comp (x := z) continuous_fst.continuousAt).mul
    (((monomial a (coeff a P)).continuous_eval.comp continuous_snd).continuousAt)).continuousWithinAt

theorem pathCont64 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) :
    ContinuousOn (fun z : ℝ × (Fin n → ℂ) => eval z.2 (path63 r P z.1))
      (Ici (1:ℝ) ×ˢ (univ : Set (Fin n → ℂ))) := by
  simp_rw [path63,multi_eval62]
  exact continuousOn_finset_sum _ fun a _ => pathTerm64 hr P a

def pathVal64 (r : ℝ) (P : MvPolynomial (Fin n) ℂ) (z : ℝ × (Fin n → ℂ)) :=
  polynomialDensity (r*z.1) (path63 r P z.1) z.2

def box64 (n : ℕ) := Icc (1:ℝ) 2 ×ˢ closedBall (0 : Fin n → ℂ) 1

theorem compact64 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ box64 n, ∀ y ∈ box64 n,
      dist (pathVal64 r P x) (pathVal64 r P y) ≤ ε + K * dist x y := by
  have c : ContinuousOn (pathVal64 r P) (box64 n) := by
    refine ((pathCont64 hr P).mono (show box64 n ⊆ Ici (1:ℝ) ×ˢ univ from
      fun z hz => ⟨hz.1.1,mem_univ _⟩)).norm.rpow (continuous_const.mul continuous_fst).continuousOn ?_
    intro z hz
    exact Or.inr (mul_pos (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hz.1.1))
  have k : IsCompact (box64 n) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM0,hM⟩ := (k.image_of_continuousOn c).isBounded.exists_pos_norm_le
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp (k.uniformContinuousOn_of_continuous c) ε hε
  refine ⟨2*M/δ,by positivity,?_⟩
  intro x hx y hy
  rcases lt_or_ge (dist x y) δ with hd|hd
  · exact (h x hx y hy hd).le.trans (le_add_of_nonneg_right (by positivity))
  have a := hM _ ⟨x,hx,rfl⟩
  have b := hM _ ⟨y,hy,rfl⟩
  rw [dist_eq_norm]
  have u := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*M/δ)
  rw [div_mul_cancel₀ _ hδ.ne'] at u
  exact (norm_sub_le _ _).trans (by linarith)
end Helson
