import Coupling64
import Torus64
import FinalMass64
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Set Filter Topology
variable {n m : ℕ} {r p a : ℝ}

theorem boundary_est64 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ p : ℝ, 1 < p → p ≤ 2 →
      dist (mass63 r P p) (torusMass64 r P) ≤ ε + K*(p-1+n*(1-p⁻¹)) := by
  obtain ⟨K,hK,h⟩ := compact64 hr P hε
  refine ⟨K,?_⟩
  intro p hp hu
  letI := bergman_law_probability n hp
  have hk := hp.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ p) hr)
  have hm : (∫ z, ‖z‖^2 ∂bergman p) = p⁻¹ := by
    have e := moment64 hp 1
    simpa [b,show 1+(p-1) = p by ring] using e
  obtain ⟨ig,eg⟩ := gap_integral64 (n := n) hp hm
  obtain ⟨it,et⟩ := phase_int64 hp hr P
  have ip := joint_cont_integrable hp (polynomial_cont hk (path63 r P p))
  rw [mass63,← et,dist_eq_norm,← integral_sub ip it]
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
    simp only [pathVal64,path63_one,mul_one,dist_eq_norm] at e
    exact e
  · rw [integral_add (integrable_const _) (ig.const_mul K),integral_const_mul,eg]
    simp

theorem boundary_limit64 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) :
    Tendsto (mass63 r P) (𝓝[>] 1) (𝓝 (torusMass64 r P)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,h⟩ := boundary_est64 hr P (half_pos he)
  have ht : Tendsto (fun t : ℝ => ε/2 + K*(t-1+n*(1-t⁻¹))) (𝓝[>] 1) (𝓝 (ε/2)) := by
    have hc : ContinuousAt (fun t : ℝ => ε/2 + K*(t-1+n*(1-t⁻¹))) 1 := by fun_prop (disch := norm_num)
    simpa using hc.continuousWithinAt (s := Ioi 1) |>.tendsto
  filter_upwards [ht.eventually (gt_mem_nhds (half_lt_self he)),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with t h1 h2 h3
  exact (h t h2 (le_of_lt h3)).trans_lt h1

#print axioms boundary_limit64
end Helson
