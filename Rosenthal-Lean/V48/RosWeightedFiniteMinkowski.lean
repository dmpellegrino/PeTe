import RosWeightedBlockHolder
open Finset
namespace RosWeighted
noncomputable section

def finiteLp {I : Type} [Fintype I] (p : ℝ) (f : I → ℝ) : ℝ :=
  ((∑ i, (f i)^p)/(Fintype.card I : ℝ))^(1/p)

theorem finiteLp_add {I : Type} [Fintype I] (p : ℝ) (hp : 1 ≤ p)
    (f g : I → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    finiteLp p (fun i => f i+g i) ≤ finiteLp p f+finiteLp p g := by
  have h := Real.Lp_add_le_of_nonneg (univ : Finset I) hp (fun i _ => hf i) (fun i _ => hg i)
  have hf' : 0 ≤ ∑ i, (f i)^p := sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _
  have hg' : 0 ≤ ∑ i, (g i)^p := sum_nonneg fun i _ => Real.rpow_nonneg (hg i) _
  have hfg : 0 ≤ ∑ i, (f i+g i)^p := sum_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hf i) (hg i)) _
  unfold finiteLp
  rw [Real.div_rpow hfg (Nat.cast_nonneg _),Real.div_rpow hf' (Nat.cast_nonneg _),
    Real.div_rpow hg' (Nat.cast_nonneg _), ← add_div]
  exact div_le_div_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem finiteLp_sum {I A : Type} [Fintype I] (S : Finset A) (p : ℝ) (hp : 1 ≤ p)
    (f : A → I → ℝ) (hf : ∀ a i, 0 ≤ f a i) :
    finiteLp p (fun i => ∑ a ∈ S, f a i) ≤ ∑ a ∈ S, finiteLp p (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [finiteLp,Real.zero_rpow (by linarith : p ≠ 0),Real.zero_rpow (inv_ne_zero (by linarith : p ≠ 0))]
  | insert a S ha ih =>
    simp_rw [sum_insert ha]
    exact (finiteLp_add p hp (f a) (fun i => ∑ b ∈ S, f b i)
      (hf a) (fun i => sum_nonneg fun b _ => hf b i)).trans (add_le_add_left ih _)

theorem finiteLp_scale {I : Type} [Fintype I] (p : ℝ) (hp : 0 < p)
    (c : ℝ) (hc : 0 ≤ c) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    finiteLp p (fun i => c*f i) = c*finiteLp p f := by
  unfold finiteLp
  simp_rw [Real.mul_rpow hc (hf _), ← mul_sum, mul_div_assoc]
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (div_nonneg
      (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _) (Nat.cast_nonneg _)),
    ← Real.rpow_mul hc, show p*(1/p)=1 by field_simp, Real.rpow_one]

theorem finiteLp_root {I : Type} [Fintype I] (p : ℝ) (hp : 0 < p)
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    finiteLp p (fun i => (v i)^(1/p)) = ((∑ i, v i)/(Fintype.card I : ℝ))^(1/p) := by
  unfold finiteLp
  simp_rw [one_div,Real.rpow_inv_rpow (hv _) hp.ne']

#print axioms finiteLp_sum
#print axioms finiteLp_scale
end
end RosWeighted
