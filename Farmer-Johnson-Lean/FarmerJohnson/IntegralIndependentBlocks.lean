import FarmerJohnson.IntegralWedgeDomination
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]

def depMass (μ : ∀ j, Ω j → ℝ) (ω : ∀ j, Ω j) : ℝ :=
  ∏ j, μ j (ω j)

omit [DecidableEq J] [(j : J) → Fintype (Ω j)] in
theorem depMass_nonneg (μ : ∀ j, Ω j → ℝ) (hμ : ∀ j a, 0 ≤ μ j a) (ω : ∀ j, Ω j) :
    0 ≤ depMass μ ω := Finset.prod_nonneg (fun j _ => hμ j (ω j))

theorem depMass_normalized (μ : ∀ j, Ω j → ℝ) (hprob : ∀ j, ∑ a, μ j a = 1) :
    ∑ ω : ∀ j, Ω j, depMass μ ω = 1 := by
  unfold depMass
  rw [← Fintype.prod_sum]
  simp_rw [hprob]
  simp

theorem depMass_marginal (μ : ∀ j, Ω j → ℝ) (hprob : ∀ j, ∑ a, μ j a = 1)
    (j : J) (f : Ω j → ℝ) :
    ∑ ω : ∀ i, Ω i, depMass μ ω * f (ω j) = ∑ a, μ j a * f a := by
  let ν : ∀ i, Ω i → ℝ := Function.update μ j (fun a => μ j a * f a)
  have hν (ω : ∀ i, Ω i) :
      (fun i => ν i (ω i)) = Function.update (fun i => μ i (ω i)) j (μ j (ω j) * f (ω j)) := by
    funext i
    by_cases hi : i=j
    · subst i
      simp [ν]
    · simp [ν, Function.update_of_ne hi]
  calc
    _ = ∑ ω : ∀ i, Ω i, ∏ i, ν i (ω i) := by
      apply Finset.sum_congr rfl
      intro ω hω
      change (∏ i, μ i (ω i))*f (ω j) = (∏ i, ν i (ω i))
      rw [hν, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
          ← Finset.mul_prod_erase Finset.univ (fun i => μ i (ω i)) (Finset.mem_univ j)]
      ring
    _ = ∏ i, ∑ a, ν i a := (Fintype.prod_sum ν).symm
    _ = _ := by
      rw [Finset.prod_eq_single j]
      · simp [ν]
      · intro i _ hi
        simp [ν,Function.update_of_ne hi,hprob i]
      · simp

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.depMass_nonneg
#print axioms FarmerJohnson.IntegralBlock.depMass_normalized
#print axioms FarmerJohnson.IntegralBlock.depMass_marginal
