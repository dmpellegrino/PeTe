import LPChunks.RootedLayerBasics

open scoped BigOperators

namespace PTGraphs
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Unit rooted mass persists through the full nonlinear clipping recursion. -/
theorem rooted_layer_dictionary_mass
    (F : ℕ → I → Finset (ProfiledRecord I J)) (theta : ℕ → ℝ)
    (K D : ℕ) (W : J → ℝ)
    (hW : ∀ j, Real.log (2*(1+(K:ℝ)*((D:ℝ)+1))) ≤ W j)
    (hF : ∀ k i, ∑ r ∈ F k i, Real.exp (-layerCost W r.2) ≤ 1)
    (hnF : ∀ k i, ∀ r ∈ F k i, r.2 ≠ 0) (k : ℕ) :
    ∀ i, ∑ r ∈ rootedLayerDictionary F theta K D k i,
      Real.exp (-layerCost (rootedLayerWeight W k) r.2) ≤ 1 := by
  have hC : (1:ℝ) ≤ 2*(1+(K:ℝ)*((D:ℝ)+1)) := by
    nlinarith only [show 0 ≤ (K:ℝ)*((D:ℝ)+1) by positivity]
  have h0 : ∀ j, 0 ≤ W j := fun j => (Real.log_nonneg hC).trans (hW j)
  induction k with
  | zero =>
    intro i
    simp only [rootedLayerDictionary, sum_empty, zero_le_one]
  | succ k ih =>
    have hmono : ∀ j, W j ≤ rootedLayerWeight W k j :=
      rooted_layer_weight_le W h0 k
    have hnew : ∀ i, ∑ r ∈ F k i,
        Real.exp (-layerCost (rootedLayerWeight W k) r.2) ≤ 1 := by
      intro i
      exact (rooted_layer_mass_mono (F k i) W (rootedLayerWeight W k)
        hmono).trans (hF k i)
    have hnon : ∀ i, ∀ r ∈ rootedLayerDictionary F theta K D k i,
        r.2 ≠ 0 := rooted_layer_dictionary_nonzero F theta K D k
    have hcharge : ∀ j, Real.log (2*(1+(K:ℝ)*((D:ℝ)+1))) ≤
        rootedLayerWeight W k j :=
      fun j => (hW j).trans (hmono j)
    intro i
    rw [rootedLayerDictionary, rootedLayerWeight]
    exact merge_dictionary_mass (F k) (rootedLayerDictionary F theta K D k)
      (theta k) K D (rootedLayerWeight W k)
      hnew ih (hnF k) hnon hcharge i

#print axioms rooted_layer_dictionary_mass

end PTGraphs

