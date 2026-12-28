import FarmerJohnson.CKEdgeExpansion
import FarmerJohnson.SamplingMinkowski

/-! Equal-size fiber means are contractions along matched pairs;
the independent-pair weighted norm is controlled by their two
fiber deviations and the mean difference. -/
open scoped BigOperators
namespace FarmerJohnson.CK
open Sampling
noncomputable section
variable {U I S : Type*} [Fintype U] [Nonempty U] [Fintype I]

omit [Nonempty U] [Fintype I] in
theorem fiberMean_comp_equiv (g : U → ℝ) (e : U ≃ U) :
    fiberMean (g ∘ e) = fiberMean g := by
  unfold fiberMean
  simp only [Function.comp_apply, e.sum_comp g]

omit [Fintype I] in
theorem fiber_mean_matching (g h : U → ℝ) (e : U ≃ U) (D : ℝ)
    (hm : ∀ v, |g v-h (e v)| ≤ D) :
    |fiberMean g-fiberMean h| ≤ D := by
  let N : ℝ := Fintype.card U
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  rw [← fiberMean_comp_equiv h e]
  unfold fiberMean
  change |(∑ v, g v)/N-(∑ v, h (e v))/N| ≤ D
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hN]
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ v, |g v-h (e v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : U, D := Finset.sum_le_sum (fun v _ => hm v)
    _ = D*N := by simp [N,mul_comm]

def uniformFiberMass (U : Type*) [Fintype U] (_ : U) : ℝ :=
  (Fintype.card U:ℝ)⁻¹

omit [Nonempty U] [Fintype I] in
theorem uniformFiberMass_nonneg (u : U) : 0 ≤ uniformFiberMass U u := by
  unfold uniformFiberMass
  positivity

omit [Fintype I] in
theorem uniformFiberMass_sum : ∑ u : U, uniformFiberMass U u = 1 := by
  have hN : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  simp only [uniformFiberMass,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  exact mul_inv_cancel₀ hN.ne'

omit [Nonempty U] [Fintype I] in
theorem weightedLp_uniform_moment (g : U → ℝ) (a p : ℝ) :
    weightedLp (uniformFiberMass U) p (fun v => g v-a) =
      Real.rpow (fiberMoment g a p) (1/p) := by
  unfold weightedLp expect fiberMoment uniformFiberMass
  rw [← Finset.mul_sum]
  congr 1
  rw [div_eq_inv_mul]
  rfl

set_option maxHeartbeats 700000 in
theorem independent_fiber_comparison (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (u v : I → S) (g : S → U → ℝ) (p C B : ℝ)
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hm : weightedLp a p (fun i => fiberMean (g (u i))-fiberMean (g (v i))) ≤ B)
    (ho : ∀ x, Real.rpow (fiberMoment (g x) (fiberMean (g x)) p) (1/p) ≤ C) :
    weightedLp (liftWeight a (fun _ => uniformFiberMass U) (fun _ => uniformFiberMass U)) p
      (fun l => g (u l.1) l.2.1-g (v l.1) l.2.2) ≤ B+2*C*(∑ i, a i)^(1/p) := by
  let μ : I → U → ℝ := fun _ => uniformFiberMass U
  let w := liftWeight a μ μ
  let f₁ : I × U × U → ℝ := fun l => g (u l.1) l.2.1-fiberMean (g (u l.1))
  let f₂ : I × U × U → ℝ := fun l => fiberMean (g (u l.1))-fiberMean (g (v l.1))
  let f₃ : I × U × U → ℝ := fun l => fiberMean (g (v l.1))-g (v l.1) l.2.2
  have hμ : ∀ i t, 0 ≤ μ i t := fun _ t => uniformFiberMass_nonneg t
  have hsum : ∀ i, ∑ t, μ i t = 1 := fun _ => uniformFiberMass_sum
  have hw : ∀ l, 0 ≤ w l := liftWeight_nonneg a μ μ ha hμ hμ
  have hp0 : 0 < p := by linarith
  let left : I → U → ℝ := fun i t => g (u i) t-fiberMean (g (u i))
  let right : I → U → ℝ := fun i t => g (v i) t-fiberMean (g (v i))
  have hleft (i : I) : weightedLp (μ i) p (left i) ≤ C := by
    change weightedLp (uniformFiberMass U) p (fun t => g (u i) t-fiberMean (g (u i))) ≤ C
    rw [weightedLp_uniform_moment]
    exact ho (u i)
  have hright (i : I) : weightedLp (μ i) p (right i) ≤ C := by
    change weightedLp (uniformFiberMass U) p (fun t => g (v i) t-fiberMean (g (v i))) ≤ C
    rw [weightedLp_uniform_moment]
    exact ho (v i)
  have h₁ : weightedLp w p f₁ ≤ C*(∑ i, a i)^(1/p) :=
    lift_Lp_left_bound a μ μ ha hμ hsum p C hp0 hC left hleft
  have h₂ : weightedLp w p f₂ ≤ B := by
    change weightedLp (liftWeight a μ μ) p
      (fun l => fiberMean (g (u l.1))-fiberMean (g (v l.1))) ≤ B
    rw [lift_Lp_constant a μ μ hsum hsum (fun i => fiberMean (g (u i))-fiberMean (g (v i))) p]
    exact hm
  have h₃ : weightedLp w p f₃ ≤ C*(∑ i, a i)^(1/p) := by
    have he : f₃ = fun l => -(g (v l.1) l.2.2-fiberMean (g (v l.1))) := by
      funext l
      dsimp [f₃]
      ring
    rw [he,weightedLp_neg]
    exact lift_Lp_right_bound a μ μ ha hsum hμ p C hp0 hC right hright
  have hdecomp : (fun l : I × U × U => g (u l.1) l.2.1-g (v l.1) l.2.2) =
      fun l => f₁ l+(f₂ l+f₃ l) := by
    funext l
    dsimp [f₁,f₂,f₃]
    ring
  rw [hdecomp]
  calc
    _ ≤ weightedLp w p f₁+weightedLp w p (fun l => f₂ l+f₃ l) :=
      weightedLp_add_le w hw p hp f₁ _
    _ ≤ weightedLp w p f₁+(weightedLp w p f₂+weightedLp w p f₃) :=
      add_le_add_left (weightedLp_add_le w hw p hp f₂ f₃) _
    _ ≤ C*(∑ i, a i)^(1/p)+(B+C*(∑ i, a i)^(1/p)) :=
      add_le_add h₁ (add_le_add h₂ h₃)
    _ = _ := by ring

omit [Fintype U] [Nonempty U] in
theorem weightedLp_scale (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p c : ℝ) (hp : 0 < p) (hc : 0 ≤ c) (f : I → ℝ) :
    weightedLp w p (fun i => c*f i) = c*weightedLp w p f := by
  unfold weightedLp expect
  simp_rw [abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _)]
  have he : (∑ i, w i*(c^p*|f i|^p)) = c^p * ∑ i, w i*|f i|^p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,Real.mul_rpow (Real.rpow_nonneg hc _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)),
    ← Real.rpow_mul hc,show p*(1/p)=1 by field_simp [hp.ne'],Real.rpow_one]

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.fiber_mean_matching
#print axioms FarmerJohnson.CK.uniformFiberMass_sum
#print axioms FarmerJohnson.CK.weightedLp_uniform_moment
#print axioms FarmerJohnson.CK.independent_fiber_comparison
#print axioms FarmerJohnson.CK.weightedLp_scale
