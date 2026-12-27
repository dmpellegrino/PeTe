import RosFinal
import RosMatrix
import RosNet
import RosExtend
open scoped ENNReal
namespace RosComplete

/-- The Euclidean section estimate of Lemma 2.4, by random signs. -/
theorem sections {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ RosMiddle.Sections p C := by
  obtain ⟨C,hC,hmgf⟩ := RosMGF.upper p hp
  let H := (2:ℝ)^(p/2)*(C+1)
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (by linarith)) (by linarith)
  have h0 : 0 < H := by linarith
  obtain ⟨A,_,net⟩ := RosNet.exists_net (show 0 < 1/(8*H^(1/p)) by positivity)
  let D := 192*(2*(A:ℝ)+1)+1
  have hD : 1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) A]
  refine ⟨max D ((4*H^(1/p))^p),hD.trans (le_max_left _ _),?_⟩
  intro b hb
  obtain ⟨s,hu,hs,hcover⟩ := net b
  let N := ⌈192*(2*(A:ℝ)+1)*(b:ℝ)^(p/2)⌉₊
  obtain ⟨hn,hN⟩ := RosBudget.ceil_bound (A:=A) hp hb
  have hbud := RosBudget.budget (p:=p) (N:=N) hb hs (Nat.le_ceil _)
  obtain ⟨T,hT⟩ := RosMatrix.net_map hp hb hn s hu hbud (hmgf b hb)
  have hn' : 0 < N := hn
  obtain ⟨J,hJ⟩ := RosExtend.extend_powered hp
    (show 0 < (2:ℝ)^(p/2)/N by positivity) hH s hcover T hT
  refine ⟨N,hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),J,?_⟩
  intro v
  exact ⟨(hJ v).1,(hJ v).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _))⟩

theorem theoremA (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal) :
    RosFinal.Conclusion p :=
  RosFinal.from_sections hp (sections hp)
#print axioms sections
#print axioms theoremA
end RosComplete
