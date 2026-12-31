import RosWeightedFrameUpperConcentration
open Finset
namespace RosWeighted
noncomputable section

theorem frame_sign_variance {k : ℕ} (u : Fin k → ℝ) :
    finiteMean (fun ε => (RosKh.S u ε)^2) = ∑ i, (u i)^2 := by
  classical
  have hi (i : Fin k) : (∑ ε, RosKh.term u i ε * RosKh.S u ε) =
      (Fintype.card (Fin k → Bool):ℝ)*(u i)^2 := by
    have hp (ε : Fin k → Bool) :
        RosKh.term u i ε * RosKh.S u ε +
        RosKh.term u i (RosKh.flip i ε) * RosKh.S u (RosKh.flip i ε) = 2*(u i)^2 := by
      rw [RosKh.neg_term,neg_mul,← sub_eq_add_neg,← mul_sub,RosKh.diff]
      unfold RosKh.term
      split <;> ring
    have hs : (∑ ε, (RosKh.term u i ε * RosKh.S u ε + RosKh.term u i (RosKh.flip i ε) * RosKh.S u (RosKh.flip i ε))) = ∑ _ : Fin k → Bool, (2:ℝ)*(u i)^2 := sum_congr rfl (fun ε _ => hp ε)
    rw [sum_add_distrib,Equiv.sum_comp (RosKh.flip i) (fun ε => RosKh.term u i ε * RosKh.S u ε),
      sum_const,nsmul_eq_mul,card_univ] at hs
    linarith
  have he (ε : Fin k → Bool) : (RosKh.S u ε)^2 = ∑ i, RosKh.term u i ε * RosKh.S u ε := by
    rw [← sum_mul]
    rw [← RosKh.S,pow_two]
  unfold finiteMean
  simp_rw [he]
  rw [sum_comm]
  simp_rw [hi]
  rw [← mul_sum,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

#print axioms frame_sign_variance
end
end RosWeighted
