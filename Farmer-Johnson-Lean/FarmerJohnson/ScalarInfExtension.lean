import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

namespace FarmerJohnson.IntegralExtension
noncomputable section
variable {I X : Type*} [PseudoMetricSpace X]

def mcInf (x : I → X) (a : I → ℝ) (K : ℝ) (z : X) : ℝ :=
  ⨅ i, a i + K*dist z (x i)

theorem anchor_lower (x : I → X) (a : I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i j, |a i-a j| ≤ K*dist (x i) (x j)) (i j : I) (z : X) :
    a i-K*dist z (x i) ≤ a j+K*dist z (x j) := by
  have ha := (abs_le.mp (h i j)).2
  have hd := dist_triangle (x i) z (x j)
  rw [dist_comm (x i) z] at hd
  linarith [mul_le_mul_of_nonneg_left hd hK]

variable [Nonempty I]
theorem mcInf_bdd (x : I → X) (a : I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i j, |a i-a j| ≤ K*dist (x i) (x j)) (z : X) :
    BddBelow (Set.range fun i => a i+K*dist z (x i)) := by
  let i : I := Classical.choice inferInstance
  exact ⟨a i-K*dist z (x i), by rintro _ ⟨j,rfl⟩; exact anchor_lower x a K hK h i j z⟩

theorem mcInf_anchor (x : I → X) (a : I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i j, |a i-a j| ≤ K*dist (x i) (x j)) (i : I) (z : X) :
    |mcInf x a K z-a i| ≤ K*dist z (x i) := by
  apply abs_le.mpr
  constructor
  · have hl : a i-K*dist z (x i) ≤ mcInf x a K z :=
      le_ciInf (fun j => anchor_lower x a K hK h i j z)
    linarith
  · have hu : mcInf x a K z ≤ a i+K*dist z (x i) :=
      ciInf_le (mcInf_bdd x a K hK h z) i
    linarith

theorem mcInf_extends (x : I → X) (a : I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i j, |a i-a j| ≤ K*dist (x i) (x j)) (i : I) :
    mcInf x a K (x i) = a i := by
  have hh := mcInf_anchor x a K hK h i (x i)
  simp only [dist_self,mul_zero] at hh
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))

theorem mcInf_one_side (x : I → X) (a : I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i j, |a i-a j| ≤ K*dist (x i) (x j)) (z w : X) :
    mcInf x a K z ≤ mcInf x a K w + K*dist z w := by
  have hh : mcInf x a K z - K*dist z w ≤ mcInf x a K w := by
    apply le_ciInf
    intro i
    have ht := ciInf_le (mcInf_bdd x a K hK h z) i
    change mcInf x a K z ≤ a i+K*dist z (x i) at ht
    have hd := mul_le_mul_of_nonneg_left (dist_triangle z w (x i)) hK
    linarith
  linarith

theorem mcInf_lipschitz_diff (x : I → X) (a : I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i j, |a i-a j| ≤ K*dist (x i) (x j)) (z w : X) :
    |mcInf x a K z - mcInf x a K w| ≤ K*dist z w := by
  apply abs_le.mpr
  constructor
  · have hh := mcInf_one_side x a K hK h w z
    rw [dist_comm w z] at hh
    linarith
  · linarith [mcInf_one_side x a K hK h z w]

end
end FarmerJohnson.IntegralExtension

#print axioms FarmerJohnson.IntegralExtension.anchor_lower
#print axioms FarmerJohnson.IntegralExtension.mcInf_bdd
#print axioms FarmerJohnson.IntegralExtension.mcInf_anchor
#print axioms FarmerJohnson.IntegralExtension.mcInf_extends
#print axioms FarmerJohnson.IntegralExtension.mcInf_one_side
#print axioms FarmerJohnson.IntegralExtension.mcInf_lipschitz_diff
