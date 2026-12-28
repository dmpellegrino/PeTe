import FarmerJohnson.IntegralEmbedding
import Mathlib.Analysis.Normed.Lp.PiLp

open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}

abbrev BlockTarget (S : Type*) (d : ℕ) :=
  PiLp 1 (fun _ : S => ℝ) × PiLp 2 (fun _ : Fin d => ℝ)

def blockMap (v : S → Fin d → ℝ) (δ : ℝ) (x : S) : BlockTarget S d :=
  ((WithLp.equiv 1 (S → ℝ)).symm (Pi.single x (δ/2)),
   (WithLp.equiv 2 (Fin d → ℝ)).symm (v x))

theorem blockMap_dist (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (x y : S) (hxy : x ≠ y) :
    dist (blockMap v δ x) (blockMap v δ y) =
      max δ (Real.sqrt (∑ i, (v x i-v y i)^2)) := by
  rw [Prod.dist_eq, PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L2]
  change max (∑ i : S, |Pi.single x (δ/2) i-Pi.single y (δ/2) i|)
    (Real.sqrt (∑ i, |v x i-v y i|^2)) = _
  simp only [sq_abs]
  have he (i : S) : |Pi.single x (δ/2) i-Pi.single y (δ/2) i| =
      (if i=x then δ/2 else 0)+(if i=y then δ/2 else 0) := by
    by_cases hx : i=x
    · subst i
      simp [Pi.single_apply, hxy, abs_of_nonneg (show 0 ≤ δ/2 by positivity)]
    · by_cases hy : i=y
      · subst i
        simp [Pi.single_apply, Ne.symm hxy, abs_of_nonneg (show 0 ≤ δ/2 by positivity)]
      · simp [Pi.single_apply, hx, hy, Ne.symm hx, Ne.symm hy]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

/-- Realize the source in the sup-norm space of all sign vectors and the
target in a product of the finite-dimensional L1 and L2 spaces. -/
theorem concrete_block_upper (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hinj : Function.Injective v)
    (hsep : ∀ x y : S, x ≠ y → δ ≤ ∑ i, |v x i-v y i|) :
    letI : MetricSpace S := MetricSpace.induced (signEmbedding ∘ v)
      ((signEmbedding_injective d).comp hinj) inferInstance
    Summing.piLExtended (blockMap v δ) 1 ≤ ENNReal.ofReal 4 := by
  letI : MetricSpace S := MetricSpace.induced (signEmbedding ∘ v)
    ((signEmbedding_injective d).comp hinj) inferInstance
  have hd (x y : S) : dist x y = ∑ i, |v x i-v y i| :=
    signEmbedding_dist (v x) (v y)
  exact finite_block_summing v δ hδ hd
    (fun x y h => (hd x y).symm ▸ hsep x y h)
    (blockMap v δ) (fun x y h => (blockMap_dist v δ hδ x y h).le)

end
end FarmerJohnson.IntegralBlock

#print axioms FarmerJohnson.IntegralBlock.blockMap_dist
#print axioms FarmerJohnson.IntegralBlock.concrete_block_upper
