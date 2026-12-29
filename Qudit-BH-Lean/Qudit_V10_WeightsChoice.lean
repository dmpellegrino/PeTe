/- Selection of a maximal multiplier on each support, Lemma 2.2. -/
import Qudit_V10_WeightedFinal
namespace QuditWeightsChoice
open scoped BigOperators
open Classical QuditWeightedFinal
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I]

theorem exists_choice (S : I → Finset V) (a b : I → ℝ) (lam : V → ℝ) (r : ℕ)
    (hE : ∀ i, (S i).Nonempty) (hcard : ∀ i, (S i).card ≤ r)
    (hlam : ∀ v, 0 ≤ lam v) (hb : admissible S b)
    (ha : ∀ i, a i = supportSum S lam i * b i) :
    ∃ rho : I → V, (∀ i, rho i ∈ S i) ∧
      (∑ v, Real.sqrt (∑ i, if rho i = v then a i ^ 2 else 0)) ≤
        (r : ℝ) * ∑ v, lam v := by
  choose rho hrho hmax using fun i => (S i).exists_max_image lam (hE i)
  refine ⟨rho, hrho, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have hl (i : I) (hi : rho i = v) : supportSum S lam i ≤ (r : ℝ) * lam v := by
    unfold supportSum
    calc
      (∑ u ∈ S i, lam u) ≤ ∑ _u ∈ S i, lam v :=
        Finset.sum_le_sum (fun u hu => hi ▸ hmax i u hu)
      _ = ((S i).card : ℝ) * lam v := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) (hlam v)
  have hcoeff (i : I) (hi : rho i = v) : a i ^ 2 ≤ ((r : ℝ) * lam v)^2 * b i^2 := by
    have hnon : 0 ≤ supportSum S lam i := Finset.sum_nonneg (fun u _ => hlam u)
    rw [ha, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnon (hl i hi) 2) (sq_nonneg _)
  have hsum : (∑ i, if rho i = v then a i^2 else 0) ≤
      ((r : ℝ) * lam v)^2 * siteEnergy S b v := by
    unfold siteEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : rho i = v
    · have hv : v ∈ S i := hi ▸ hrho i
      simp only [if_pos hi, if_pos hv]
      exact hcoeff i hi
    · simp only [if_neg hi]
      split_ifs <;> positivity
  have hsq : (∑ i, if rho i = v then a i^2 else 0) ≤ ((r : ℝ) * lam v)^2 := by
    refine hsum.trans ?_
    simpa using mul_le_mul_of_nonneg_left (hb.2 v) (sq_nonneg ((r : ℝ) * lam v))
  exact Real.sqrt_le_iff.2 ⟨mul_nonneg (Nat.cast_nonneg r) (hlam v), hsq⟩
#print axioms exists_choice
end
end QuditWeightsChoice
