import Stirling68
import Kwapien67
noncomputable section
namespace Helson
open Real Filter Topology MvPolynomial

theorem lower68 {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 1 ≤ a) (hu : a ≤ 2)
    {K : ℝ} (hK : ∀ n : ℕ, ∀ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m →
      (∑ j ∈ P.support, coeffMass64 (a-1) P j) ≤ K * (haarMass64 (2/a) P)^a)
    (ht : Tendsto (fun n => haarMass64 (2/a) (normalized67 n m)) atTop
      (𝓝 (Gamma (1+(m:ℝ)/a)))) :
    exp (-8) * (m:ℝ)^(-(a-1)/2) ≤ K := by
  have ap : 0 < a := by linarith
  have gp := Gamma_pos_of_pos (show 0 < 1+(m:ℝ)/a by positivity)
  refine (stirling_ratio68 hm ha hu).trans ((div_le_iff₀ (Real.rpow_pos_of_pos gp a)).mpr ?_)
  have hl := kwapien_limit67 m (a-1)
  rw [show 1+(a-1) = a by ring] at hl
  have hr : Tendsto (fun n => K * (haarMass64 (2/a) (normalized67 n m))^a) atTop (𝓝 (K * (Gamma (1+(m:ℝ)/a))^a)) := (ht.rpow_const (Or.inl gp.ne')).const_mul K
  exact le_of_tendsto_of_tendsto' hl hr
    (fun n => hK n (normalized67 n m) (kwapien_homogeneous67 n m _))

#print axioms lower68
end Helson
