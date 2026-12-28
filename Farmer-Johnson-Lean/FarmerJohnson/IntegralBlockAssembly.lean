import FarmerJohnson.IntegralIndependentBlocks
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The block laws are genuinely independent, even with varying finite
sample spaces. The cross-block bound and the radial bound are precisely
those supplied by pointed blocks in the sup-norm direct sum. -/
theorem independent_wedge_summing (T : X → Y) (lab : X → J)
    (g : ∀ j, Ω j → X → ℝ) (R : X → ℝ)
    (μ : ∀ j, Ω j → ℝ) (hμ : ∀ j a, 0 ≤ μ j a) (hprob : ∀ j, ∑ a, μ j a=1)
    (hR : ∀ x (a : Ω (lab x)), |g (lab x) a x| ≤ R x)
    (hs : ∀ j (a : Ω j) x y, lab x=j → lab y=j → |g j a x-g j a y| ≤ dist x y)
    (hc : ∀ x y, lab x≠lab y → max (R x) (R y) ≤ dist x y)
    (hS : ∀ j x y, lab x=j → lab y=j →
      dist (T x) (T y) ≤ 4 * ∑ a, μ j a * |g j a x-g j a y|)
    (hC : ∀ x y, lab x≠lab y → dist (T x) (T y) ≤
      4 * ((∑ a, μ (lab x) a * |g (lab x) a x|) +
            (∑ b, μ (lab y) b * |g (lab y) b y|))) :
    Summing.piLExtended T 1 ≤ ENNReal.ofReal 16 := by
  let G (ω : ∀ j, Ω j) (x : X) := g (lab x) (ω (lab x)) x
  refine finite_wedge_summing T lab G R (depMass μ) (depMass_nonneg μ hμ)
    (depMass_normalized μ hprob) (fun ω x => hR x (ω (lab x))) ?_ hc ?_ ?_
  · intro ω x y hxy
    have hh := hs (lab x) (ω (lab x)) x y rfl hxy.symm
    unfold G
    revert hh
    generalize lab x = j at *
    generalize lab y = k at *
    subst k
    intro hh
    exact hh
  · intro x y hxy
    have hh := hS (lab x) x y rfl hxy.symm
    unfold G
    revert hh
    generalize lab x = j at *
    generalize lab y = k at *
    subst k
    intro hh
    rw [depMass_marginal μ hprob j (fun a => |g j a x-g j a y|)]
    exact hh
  · intro x y hxy
    have hh := hC x y hxy
    unfold G
    simp_rw [mul_add,Finset.sum_add_distrib,
      depMass_marginal μ hprob (lab x) (fun a => |g (lab x) a x|),
      depMass_marginal μ hprob (lab y) (fun a => |g (lab y) a y|)]
    exact hh

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.independent_wedge_summing
