import FarmerJohnson.SamplingComparison

/-! Uniform finite-fiber laws and their exact coupling under finite bijections.
The embeddings need not exhaust the ambient space. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.UniformPushforward

variable {A B W : Type*} [Fintype A] [Fintype B] [Fintype W]

def mass (f : A → W) (w : W) : ℝ := by
  classical
  exact ∑ a, if f a=w then (Fintype.card A:ℝ)⁻¹ else 0

def coupling (f : A → W) (g : A → W) (z : W × W) : ℝ :=
  mass (fun a => (f a,g a)) z

omit [Fintype W] in
theorem mass_nonneg (f : A → W) (w : W) : 0 ≤ mass f w := by
  classical
  unfold mass
  apply Finset.sum_nonneg
  intro a ha
  split <;> positivity

theorem mass_sum_one [Nonempty A] (f : A → W) : ∑ w, mass f w = 1 := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have h : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_inv_cancel₀ h

omit [Fintype W] in
theorem mass_support (f : A → W) (w : W) (h : mass f w ≠ 0) : ∃ a, f a = w := by
  classical
  by_contra! hn
  apply h
  simp [mass, hn]

omit [Fintype W] in
theorem mass_equiv (f : B → W) (e : A ≃ B) (w : W) :
    mass (f ∘ e) w = mass f w := by
  classical
  unfold mass
  rw [Fintype.card_congr e]
  exact Equiv.sum_comp e (fun b => if f b=w then (Fintype.card B:ℝ)⁻¹ else 0)

omit [Fintype W] in
theorem coupling_nonneg (f g : A → W) (z : W × W) : 0 ≤ coupling f g z :=
  mass_nonneg _ _

theorem coupling_row (f g : A → W) (u : W) :
    (∑ v, coupling f g (u,v)) = mass f u := by
  classical
  unfold coupling mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : f a=u
  · simp [Prod.ext_iff,h]
  · simp [Prod.ext_iff,h]

theorem coupling_col (f g : A → W) (v : W) :
    (∑ u, coupling f g (u,v)) = mass g v := by
  classical
  unfold coupling mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : g a=v
  · simp [Prod.ext_iff,h]
  · simp [Prod.ext_iff,h]

theorem expect_mass (f : A → W) (c : W → ℝ) :
    Sampling.expect (mass f) c = ∑ a, (Fintype.card A:ℝ)⁻¹*c (f a) := by
  classical
  unfold Sampling.expect mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp [apply_ite]

theorem coupling_cost [Nonempty A] (f g : A → W) (d : W → W → ℝ) (r : ℝ)
    (h : ∀ a, d (f a) (g a)=r) :
    Sampling.expect (coupling f g) (fun uv => d uv.1 uv.2) = r := by
  unfold coupling
  rw [expect_mass]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end FarmerJohnson.UniformPushforward

#print axioms FarmerJohnson.UniformPushforward.mass_sum_one
#print axioms FarmerJohnson.UniformPushforward.mass_support
#print axioms FarmerJohnson.UniformPushforward.mass_equiv
#print axioms FarmerJohnson.UniformPushforward.coupling_row
#print axioms FarmerJohnson.UniformPushforward.coupling_col
#print axioms FarmerJohnson.UniformPushforward.coupling_cost
