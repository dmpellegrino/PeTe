import FarmerJohnson.SamplingOscillation
import Mathlib.Analysis.MeanInequalities

/-! Weighted Minkowski on the actual disjoint union of lifted tests.
This formalizes the manuscript's sampling comparison once the means
are admissible and the scalar deviations have a common bound. -/
open scoped BigOperators
namespace FarmerJohnson.Sampling
noncomputable section

variable {A I U : Type*} [Fintype A] [Fintype I] [Fintype U]

def weightedLp (w : A → ℝ) (p : ℝ) (f : A → ℝ) : ℝ :=
  (expect w (fun a => |f a|^p))^(1/p)

theorem weightedLp_nonneg (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (p : ℝ) (f : A → ℝ) :
    0 ≤ weightedLp w p f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (hw a) (Real.rpow_nonneg (abs_nonneg _) _)) _

theorem weightedLp_neg (w : A → ℝ) (p : ℝ) (f : A → ℝ) :
    weightedLp w p (fun a => -f a) = weightedLp w p f := by
  simp only [weightedLp, abs_neg]

/-- Weighted version of Mathlib's finite Minkowski inequality. -/
theorem weightedLp_add_le (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (p : ℝ) (hp : 1 ≤ p) (f g : A → ℝ) :
    weightedLp w p (fun a => f a+g a) ≤ weightedLp w p f+weightedLp w p g := by
  have hp0 : 0 < p := by linarith
  have hscale (a : A) (t : ℝ) : |(w a)^(1/p)*t|^p = w a*|t|^p := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw a) _),
      Real.mul_rpow (Real.rpow_nonneg (hw a) _) (abs_nonneg _),
      ← Real.rpow_mul (hw a), show (1/p)*p=1 by field_simp [hp0.ne'], Real.rpow_one]
  have H := Real.Lp_add_le Finset.univ
    (fun a => (w a)^(1/p)*f a) (fun a => (w a)^(1/p)*g a) hp
  simp_rw [← mul_add, hscale] at H
  exact H

/-- In the lifted test, each pair index receives the original weight
times the two independent finite sampling masses. -/
def liftWeight (a : I → ℝ) (μ ν : I → U → ℝ) (l : I × U × U) : ℝ :=
  a l.1 * μ l.1 l.2.1 * ν l.1 l.2.2

omit [Fintype I] [Fintype U] in
theorem liftWeight_nonneg (a : I → ℝ) (μ ν : I → U → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hμ : ∀ i u, 0 ≤ μ i u) (hν : ∀ i u, 0 ≤ ν i u)
    (l : I × U × U) : 0 ≤ liftWeight a μ ν l :=
  mul_nonneg (mul_nonneg (ha _) (hμ _ _)) (hν _ _)

theorem lift_expect_left (a : I → ℝ) (μ ν : I → U → ℝ)
    (hν : ∀ i, ∑ u, ν i u = 1) (f : I → U → ℝ) :
    expect (liftWeight a μ ν) (fun l => f l.1 l.2.1) =
      ∑ i, a i*expect (μ i) (f i) := by
  unfold expect liftWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = (a i * μ i u * f i u)*∑ v, ν i v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by rw [hν i, mul_one]; ring

theorem lift_expect_right (a : I → ℝ) (μ ν : I → U → ℝ)
    (hμ : ∀ i, ∑ u, μ i u = 1) (f : I → U → ℝ) :
    expect (liftWeight a μ ν) (fun l => f l.1 l.2.2) =
      ∑ i, a i*expect (ν i) (f i) := by
  unfold expect liftWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = (a i * ν i v * f i v)*∑ u, μ i u := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by rw [hμ i, mul_one]; ring

theorem lift_expect_constant (a : I → ℝ) (μ ν : I → U → ℝ)
    (hμ : ∀ i, ∑ u, μ i u = 1) (hν : ∀ i, ∑ u, ν i u = 1) (f : I → ℝ) :
    expect (liftWeight a μ ν) (fun l => f l.1) = expect a f := by
  rw [lift_expect_left a μ ν hν (fun i _ => f i)]
  unfold expect
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, hμ i, one_mul]

theorem lift_Lp_constant (a : I → ℝ) (μ ν : I → U → ℝ)
    (hμ : ∀ i, ∑ u, μ i u = 1) (hν : ∀ i, ∑ u, ν i u = 1)
    (f : I → ℝ) (p : ℝ) :
    weightedLp (liftWeight a μ ν) p (fun l => f l.1) = weightedLp a p f := by
  unfold weightedLp
  rw [lift_expect_constant a μ ν hμ hν (fun i => |f i|^p)]

/-- A common per-fiber Lp bound δ yields the global bound
δ times the p-root of the total original test weight. -/
theorem weightedLp_from_fiber_bound (a : I → ℝ) (μ : I → U → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hμ : ∀ i u, 0 ≤ μ i u)
    (p δ : ℝ) (hp : 0 < p) (hδ : 0 ≤ δ) (f : I → U → ℝ)
    (hf : ∀ i, weightedLp (μ i) p (f i) ≤ δ) :
    (∑ i, a i*expect (μ i) (fun u => |f i u|^p))^(1/p) ≤
      δ*(∑ i, a i)^(1/p) := by
  have hn (i : I) : 0 ≤ expect (μ i) (fun u => |f i u|^p) :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hμ i u) (Real.rpow_nonneg (abs_nonneg _) _)
  have hpInv : 0 < 1/p := by positivity
  have hpow (i : I) : expect (μ i) (fun u => |f i u|^p) ≤ δ^p := by
    have H := Real.rpow_le_rpow (Real.rpow_nonneg (hn i) _) (hf i) hp.le
    change ((expect (μ i) (fun u => |f i u|^p))^(1/p))^p ≤ δ^p at H
    rwa [← Real.rpow_mul (hn i), show (1/p)*p=1 by field_simp [hp.ne'], Real.rpow_one] at H
  have hs : (∑ i, a i*expect (μ i) (fun u => |f i u|^p)) ≤ δ^p*∑ i, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm (δ^p)]
      exact mul_le_mul_of_nonneg_left (hpow i) (ha i)
  calc
    _ ≤ (δ^p*∑ i, a i)^(1/p) := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hn i)) hs hpInv.le
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hδ _) (Finset.sum_nonneg fun i _ => ha i),
        ← Real.rpow_mul hδ, show p*(1/p)=1 by field_simp [hp.ne'], Real.rpow_one]

theorem lift_Lp_left_bound (a : I → ℝ) (μ ν : I → U → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hμ : ∀ i u, 0 ≤ μ i u) (hν : ∀ i, ∑ u, ν i u = 1)
    (p δ : ℝ) (hp : 0 < p) (hδ : 0 ≤ δ) (f : I → U → ℝ)
    (hf : ∀ i, weightedLp (μ i) p (f i) ≤ δ) :
    weightedLp (liftWeight a μ ν) p (fun l => f l.1 l.2.1) ≤
      δ*(∑ i, a i)^(1/p) := by
  unfold weightedLp
  rw [lift_expect_left a μ ν hν (fun i u => |f i u|^p)]
  exact weightedLp_from_fiber_bound a μ ha hμ p δ hp hδ f hf

theorem lift_Lp_right_bound (a : I → ℝ) (μ ν : I → U → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hμ : ∀ i, ∑ u, μ i u = 1) (hν : ∀ i u, 0 ≤ ν i u)
    (p δ : ℝ) (hp : 0 < p) (hδ : 0 ≤ δ) (f : I → U → ℝ)
    (hf : ∀ i, weightedLp (ν i) p (f i) ≤ δ) :
    weightedLp (liftWeight a μ ν) p (fun l => f l.1 l.2.2) ≤
      δ*(∑ i, a i)^(1/p) := by
  unfold weightedLp
  rw [lift_expect_right a μ ν hμ (fun i u => |f i u|^p)]
  exact weightedLp_from_fiber_bound a ν ha hν p δ hp hδ f hf

/-- Exact sampling Minkowski comparison for the independent lifted
pairs, with no informal expectations or estimated sums. G and H are
the means at the two endpoints; D is their admissible scalar bound. -/
theorem lifted_sampling_comparison (a : I → ℝ) (μ ν : I → U → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hμ : ∀ i u, 0 ≤ μ i u) (hν : ∀ i u, 0 ≤ ν i u)
    (hμsum : ∀ i, ∑ u, μ i u = 1) (hνsum : ∀ i, ∑ u, ν i u = 1)
    (p δ D : ℝ) (hp : 1 ≤ p) (hδ : 0 ≤ δ) (g : U → ℝ) (G H : I → ℝ)
    (hmean : weightedLp a p (fun i => G i-H i) ≤ D)
    (hleft : ∀ i, weightedLp (μ i) p (fun u => g u-G i) ≤ δ)
    (hright : ∀ i, weightedLp (ν i) p (fun u => g u-H i) ≤ δ) :
    weightedLp (liftWeight a μ ν) p (fun l => g l.2.1-g l.2.2) ≤
      D+2*δ*(∑ i, a i)^(1/p) := by
  let w := liftWeight a μ ν
  let f₁ : I × U × U → ℝ := fun l => g l.2.1-G l.1
  let f₂ : I × U × U → ℝ := fun l => G l.1-H l.1
  let f₃ : I × U × U → ℝ := fun l => H l.1-g l.2.2
  have hw : ∀ l, 0 ≤ w l := liftWeight_nonneg a μ ν ha hμ hν
  have hp0 : 0 < p := by linarith
  have h₁ : weightedLp w p f₁ ≤ δ*(∑ i, a i)^(1/p) :=
    lift_Lp_left_bound a μ ν ha hμ hνsum p δ hp0 hδ (fun i u => g u-G i) hleft
  have h₂ : weightedLp w p f₂ ≤ D := by
    change weightedLp (liftWeight a μ ν) p (fun l => G l.1-H l.1) ≤ D
    rw [lift_Lp_constant a μ ν hμsum hνsum (fun i => G i-H i) p]
    exact hmean
  have h₃ : weightedLp w p f₃ ≤ δ*(∑ i, a i)^(1/p) := by
    have hneg : f₃ = (fun l => -(g l.2.2-H l.1)) := by funext l; dsimp [f₃]; ring
    rw [hneg, weightedLp_neg]
    exact lift_Lp_right_bound a μ ν ha hμsum hν p δ hp0 hδ (fun i u => g u-H i) hright
  have hdecomp : (fun l : I × U × U => g l.2.1-g l.2.2) =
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
    _ ≤ δ*(∑ i, a i)^(1/p)+(D+δ*(∑ i, a i)^(1/p)) :=
      add_le_add h₁ (add_le_add h₂ h₃)
    _ = _ := by ring

end
end FarmerJohnson.Sampling

#print axioms FarmerJohnson.Sampling.weightedLp_nonneg
#print axioms FarmerJohnson.Sampling.weightedLp_neg
#print axioms FarmerJohnson.Sampling.weightedLp_add_le
#print axioms FarmerJohnson.Sampling.liftWeight_nonneg
#print axioms FarmerJohnson.Sampling.lift_expect_left
#print axioms FarmerJohnson.Sampling.lift_expect_right
#print axioms FarmerJohnson.Sampling.lift_expect_constant
#print axioms FarmerJohnson.Sampling.lift_Lp_constant
#print axioms FarmerJohnson.Sampling.weightedLp_from_fiber_bound
#print axioms FarmerJohnson.Sampling.lift_Lp_left_bound
#print axioms FarmerJohnson.Sampling.lift_Lp_right_bound
#print axioms FarmerJohnson.Sampling.lifted_sampling_comparison
