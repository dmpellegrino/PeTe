import FarmerJohnson.CKTailMoment
import Mathlib.Analysis.MeanInequalitiesPow

/-! Centering the finite layer-cake estimate at the arithmetic mean
instead of the median, with the manuscript's factor two. -/
open scoped BigOperators NNReal
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def fiberMean (g : V → ℝ) : ℝ := (∑ v, g v)/(Fintype.card V:ℝ)

def fiberMoment (g : V → ℝ) (a p : ℝ) : ℝ :=
  (∑ v, Real.rpow |g v-a| p)/(Fintype.card V:ℝ)

theorem fiberMoment_nonneg (g : V → ℝ) (a p : ℝ) : 0 ≤ fiberMoment g a p := by
  unfold fiberMoment
  exact div_nonneg (Finset.sum_nonneg (fun v _ => Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)

theorem mean_deviation_le_moment (g : V → ℝ) (a p : ℝ) (hp : 1 ≤ p) :
    Real.rpow |fiberMean g-a| p ≤ fiberMoment g a p := by
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hmean : fiberMean g-a = (∑ v, (g v-a))/N := by
    unfold fiberMean
    change (∑ v, g v)/N - a = _
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    change _ = ((∑ v, g v)-N*a)/N
    field_simp
  have habs : |fiberMean g-a| ≤ (∑ v, |g v-a|)/N := by
    rw [hmean,abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le
  have H := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : V => N⁻¹) (fun v : V => |g v-a|)
    (fun _ _ => inv_nonneg.mpr hN.le) (by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      change N*N⁻¹ = 1
      exact mul_inv_cancel₀ hN.ne') (fun _ _ => abs_nonneg _) hp
  rw [← Finset.mul_sum,← Finset.mul_sum] at H
  have H' : ((∑ v, |g v-a|)/N) ^ p ≤ (∑ v, |g v-a| ^ p)/N := by
    simpa only [div_eq_inv_mul] using H
  unfold fiberMoment
  exact (Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)).trans H'

theorem rpow_add_two_bound (x y p : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    (x+y)^p ≤ (2:ℝ)^(p-1)*(x^p+y^p) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (⟨x,hx⟩ : ℝ≥0) ⟨y,hy⟩ hp

theorem fiberMoment_mean_le (g : V → ℝ) (a p : ℝ) (hp : 1 ≤ p) :
    fiberMoment g (fiberMean g) p ≤ (2:ℝ)^p * fiberMoment g a p := by
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hp0 : 0 ≤ p := by linarith
  have hd : |fiberMean g-a|^p ≤ fiberMoment g a p := mean_deviation_le_moment g a p hp
  have hpoint (v : V) : |g v-fiberMean g|^p ≤
      (2:ℝ)^(p-1)*(|g v-a|^p+|fiberMean g-a|^p) := by
    have h := abs_add_le (g v-a) (a-fiberMean g)
    rw [show (g v-a)+(a-fiberMean g) = g v-fiberMean g by ring,
      abs_sub_comm a (fiberMean g)] at h
    exact (Real.rpow_le_rpow (abs_nonneg _) h hp0).trans
      (rpow_add_two_bound _ _ p (abs_nonneg _) (abs_nonneg _) hp)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpoint v)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hsum
  change (∑ v, |g v-fiberMean g|^p) ≤ (2:ℝ)^(p-1)*((∑ v, |g v-a|^p)+N*|fiberMean g-a|^p) at hsum
  have hd' : N*|fiberMean g-a|^p ≤ ∑ v, |g v-a|^p := by
    have H := (le_div_iff₀ hN).mp hd
    rw [mul_comm]
    exact H
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left (add_le_add_left hd' _) (Real.rpow_nonneg (by norm_num) _))
  have he : (2:ℝ)^(p-1)*2 = (2:ℝ)^p := by
    calc
      (2:ℝ)^(p-1)*2 = (2:ℝ)^(p-1)*(2:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = (2:ℝ)^(p-1+1) := (Real.rpow_add (by norm_num) _ _).symm
      _ = _ := by rw [sub_add_cancel]
  have hsum'' : (∑ v, |g v-fiberMean g|^p) ≤ (2:ℝ)^p*(∑ v, |g v-a|^p) := by
    calc
      _ ≤ _ := hsum'
      _ = ((2:ℝ)^(p-1)*2)*(∑ v, |g v-a|^p) := by ring
      _ = _ := by rw [he]
  unfold fiberMoment
  change (∑ v, |g v-fiberMean g|^p)/N ≤ _ * ((∑ v, |g v-a|^p)/N)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum'' hN.le

/-- The stated C_p = 2 times the pth root of the convergent geometric
increment series controls the mean-centered Lp oscillation. -/
theorem expander_fiber_oscillation (adj : V → V → Prop) (g : V → ℝ)
    (δ p q : ℝ) (hδ : 0 < δ) (hp : 1 ≤ p) (hq : 1 < q)
    (hg : ∀ v w, adj v w → |g v-g w| ≤ δ)
    (hexp : ∀ A : Finset V, 2*A.card ≤ Fintype.card V →
      q*(A.card:ℝ) ≤ ((closedNbrs adj A).card:ℝ)) :
    Real.rpow (fiberMoment g (fiberMean g) p) (1/p) ≤
      2*Real.rpow (∑' k : ℕ, powerIncrement p k * (q^k)⁻¹) (1/p)*δ := by
  have hp' : 0 < p := by linarith
  obtain ⟨a,ha⟩ := exists_median_absTail_probability adj g δ q hδ.le (by linarith) hg hexp
  let S := ∑' k : ℕ, powerIncrement p k * (q^k)⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun k => mul_nonneg (powerIncrement_nonneg p hp'.le k) (by positivity)
  have H : fiberMoment g a p ≤ δ^p*S := finite_tail_moment g a δ p q hδ hp' hq ha
  have H' := (fiberMoment_mean_le g a p hp).trans
    (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (by norm_num) _))
  have H'' : fiberMoment g (fiberMean g) p ≤ (2*δ)^p*S := by
    rw [Real.mul_rpow (by norm_num) hδ.le]
    rwa [mul_assoc]
  have Hfinal := Real.rpow_le_rpow (fiberMoment_nonneg g _ _) H'' (by positivity : 0 ≤ 1/p)
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) p) hS, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp'.ne', Real.rpow_one] at Hfinal
  change fiberMoment g (fiberMean g) p ^ (1/p) ≤ 2 * S^(1/p)*δ
  calc
    _ ≤ _ := Hfinal
    _ = _ := by ring

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.mean_deviation_le_moment
#print axioms FarmerJohnson.CK.rpow_add_two_bound
#print axioms FarmerJohnson.CK.fiberMoment_mean_le
#print axioms FarmerJohnson.CK.expander_fiber_oscillation
