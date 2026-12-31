import RosWeightedEndpointAggregate
import RosKh
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] [InnerProductSpace ℝ K]

theorem endpoint_khintchine (p : ℝ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (a : Fin n→K),
    (∑ ε : Fin n→Bool, ‖∑ i, if ε i then a i else -a i‖^p)
      ≤ (Fintype.card (Fin n→Bool):ℝ)*C*(∑ i, ‖a i‖^2)^(p/2) := by
  obtain ⟨c,hc,h⟩ := RosKh.real p hp
  refine ⟨(3:ℝ)^p*(2*c),by positivity,?_⟩
  intro n a
  let z := fun ε : Fin n→Bool => ∑ i, if ε i then a i else -a i
  have hz (ε : Fin n→Bool) : ‖z ε‖≤ |RCLike.re (z ε)|+|RCLike.im (z ε)| := by
    have he : ‖z ε‖^2 = (RCLike.re (z ε))^2+(RCLike.im (z ε))^2 := by
      rw [RCLike.norm_sq_eq_def]; ring
    nlinarith [abs_nonneg (RCLike.re (z ε)),abs_nonneg (RCLike.im (z ε)),
      sq_abs (RCLike.re (z ε)),sq_abs (RCLike.im (z ε)),
      mul_nonneg (abs_nonneg (RCLike.re (z ε))) (abs_nonneg (RCLike.im (z ε))),
      norm_nonneg (z ε)]
  have hpwr (ε : Fin n→Bool) : ‖z ε‖^p ≤ (3:ℝ)^p*(|RCLike.re (z ε)|^p+|RCLike.im (z ε)|^p) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (hz ε) hp.le).trans ?_
    simpa [Real.zero_rpow hp.ne'] using endpoint_sum_three_pow p |RCLike.re (z ε)| |RCLike.im (z ε)| 0 hp.le (abs_nonneg _) (abs_nonneg _) le_rfl
  have hre (ε : Fin n→Bool) : RCLike.re (z ε) = ∑ i, if ε i then RCLike.re (a i) else -RCLike.re (a i) := by
    unfold z
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  have him (ε : Fin n→Bool) : RCLike.im (z ε) = ∑ i, if ε i then RCLike.im (a i) else -RCLike.im (a i) := by
    unfold z
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  have hr := h n (fun i=>RCLike.re (a i))
  have hi := h n (fun i=>RCLike.im (a i))
  simp only [← hre] at hr
  simp only [← him] at hi
  have hR : (∑ i, (RCLike.re (a i))^2)≤∑ i, ‖a i‖^2 := sum_le_sum fun i _ => by
    rw [← sq_abs (RCLike.re (a i))]
    exact pow_le_pow_left₀ (abs_nonneg _) (RCLike.abs_re_le_norm _) _
  have hI : (∑ i, (RCLike.im (a i))^2)≤∑ i, ‖a i‖^2 := sum_le_sum fun i _ => by
    rw [← sq_abs (RCLike.im (a i))]
    exact pow_le_pow_left₀ (abs_nonneg _) (RCLike.abs_im_le_norm _) _
  have hhR := hr.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sum_nonneg fun i _=>sq_nonneg _) hR (by linarith : 0≤p/2)) (by positivity))
  have hhI := hi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sum_nonneg fun i _=>sq_nonneg _) hI (by linarith : 0≤p/2)) (by positivity))
  change (∑ ε, ‖z ε‖^p) ≤ _
  refine (sum_le_sum fun ε _=>hpwr ε).trans ?_
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add hhR hhI) (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
  ring

#print axioms endpoint_khintchine
end
end RosWeighted
