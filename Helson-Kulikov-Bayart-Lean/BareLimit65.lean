import Bare65
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Set Filter Topology Metric
variable {n m : ℕ} {r p a : ℝ}

def bareVal65 (r : ℝ) (P : MvPolynomial (Fin n) ℂ) (z : ℝ × (Fin n → ℂ)) :=
  polynomialDensity (r*z.1) P z.2

theorem bare_compact65 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ box64 n, ∀ y ∈ box64 n,
      dist (bareVal65 r P x) (bareVal65 r P y) ≤ ε + K * dist x y := by
  have c : ContinuousOn (bareVal65 r P) (box64 n) := by
    refine (P.continuous_eval.comp continuous_snd).continuousOn.norm.rpow
      (continuous_const.mul continuous_fst).continuousOn ?_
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

theorem bare_est65 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ p : ℝ, 1 < p → p ≤ 2 →
      dist (bareMass65 r P p) (torusMass64 r P) ≤ ε + K*(p-1+n*(1-p⁻¹)) := by
  obtain ⟨K,hK,h⟩ := bare_compact65 hr P hε
  refine ⟨K,?_⟩
  intro p hp hu
  letI := bergman_law_probability n hp
  have hk := hp.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ p) hr)
  have hm : (∫ z, ‖z‖^2 ∂bergman p) = p⁻¹ := by
    have e := moment64 hp 1
    simpa [b,show 1+(p-1) = p by ring] using e
  obtain ⟨ig,eg⟩ := gap_integral64 (n := n) hp hm
  obtain ⟨it,et⟩ := phase_int64 hp hr P
  have ip := joint_cont_integrable hp (polynomial_cont hk P)
  rw [bareMass65,← et,dist_eq_norm,← integral_sub ip it]
  refine (norm_integral_le_integral_norm _).trans ?_
  have ib : Integrable (fun y => ε + K*gap64 p y) (bergmanLaw n p) :=
    (integrable_const ε).add (ig.const_mul K)
  refine (integral_mono_ae (ip.sub it).norm ib ?_).trans_eq ?_
  · filter_upwards [interior_ae n hp] with y hy
    have hx : (p,y) ∈ box64 n := by
      refine ⟨⟨hp.le,hu⟩,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun j => (hy j).le
    have hz : ((1:ℝ),phase64 y) ∈ box64 n := by
      refine ⟨⟨le_rfl,by norm_num⟩,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun j => (norm_dir64 _).le
    have hd := gap_distance64 hp y (phase64 y) hy (fun j => dist_dir64 _ (hy j))
    have e := (h _ hx _ hz).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hK))
    simp only [bareVal65,mul_one,dist_eq_norm] at e
    exact e
  · rw [integral_add (integrable_const _) (ig.const_mul K),integral_const_mul,eg]
    simp

theorem bare_limit65 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) :
    Tendsto (bareMass65 r P) (𝓝[>] 1) (𝓝 (haarMass64 r P)) := by
  rw [← haar_mass64 hr P]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,h⟩ := bare_est65 hr P (half_pos he)
  have ht : Tendsto (fun t : ℝ => ε/2 + K*(t-1+n*(1-t⁻¹))) (𝓝[>] 1) (𝓝 (ε/2)) := by
    have hc : ContinuousAt (fun t : ℝ => ε/2 + K*(t-1+n*(1-t⁻¹))) 1 := by fun_prop (disch := norm_num)
    simpa using hc.continuousWithinAt (s := Ioi 1) |>.tendsto
  filter_upwards [ht.eventually (gt_mem_nhds (half_lt_self he)),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with t h1 h2 h3
  exact (h t h2 (le_of_lt h3)).trans_lt h1

#print axioms bare_limit65
end Helson
