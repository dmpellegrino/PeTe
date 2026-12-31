import HypercontractiveV11

namespace CyclicBH
open Finset

noncomputable def uniformMean (q : ℕ) [NeZero q] (g : ZMod q → ℝ) : ℝ :=
  (∑ z, g z)/(q:ℝ)

noncomputable def uniformVariance (q : ℕ) [NeZero q] (g : ZMod q → ℝ) : ℝ :=
  uniformMean q (fun z => (g z)^2) - (uniformMean q g)^2

theorem pottsSingleSite_apply (q : ℕ) [NeZero q] (ρ : ℝ)
    (g : ZMod q → ℝ) (x : ZMod q) :
    ∑ y, pottsKernel q ρ x y * g y =
      ρ*g x + (1-ρ)*uniformMean q g := by
  classical
  unfold pottsKernel uniformMean
  simp_rw [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  have h : (∑ y, (if x = y then (1:ℝ) else 0)*g y) = g x := by
    rw [sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  rw [h]
  ring

/-- The exact variance identity for the single-coordinate Markov operator. -/
theorem pottsSingleSite_energy (q : ℕ) [NeZero q] (ρ : ℝ) (g : ZMod q → ℝ) :
    (∑ x, (∑ y, pottsKernel q ρ x y * g y)^2)/(q:ℝ) =
      (uniformMean q g)^2 + ρ^2*uniformVariance q g := by
  let M := uniformMean q g
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsum : ∑ x, (ρ*g x + (1-ρ)*M)^2 =
      ρ^2*(∑ x, (g x)^2) + (2*ρ*(1-ρ)*M)*(∑ x, g x) + (q:ℝ)*((1-ρ)*M)^2 := by
    calc
      _ = ∑ x, (ρ^2*(g x)^2 + (2*ρ*(1-ρ)*M)*g x + ((1-ρ)*M)^2) := by
        apply sum_congr rfl
        intro x _
        ring
      _ = _ := by simp [sum_add_distrib, ← mul_sum, ZMod.card, nsmul_eq_mul]
  simp_rw [pottsSingleSite_apply]
  change (∑ x, (ρ*g x + (1-ρ)*M)^2)/(q:ℝ) = _
  rw [hsum]
  unfold uniformVariance M uniformMean
  field_simp
  ring

/-- The only remaining one-site analytic estimate in the sharp Potts proof,
expressed directly as a sharp uniform variance inequality. -/
theorem pottsSingleSiteHC_iff_variance (q : ℕ) [NeZero q] (p ρ : ℝ) :
    FiniteKernelHC (pottsKernel q ρ) p ((q:ℝ)^(1-2/p)) ↔
      ∀ g : ZMod q → ℝ, (∀ y, 0 ≤ g y) →
      (uniformMean q g)^2 + ρ^2 * uniformVariance q g ≤
        (uniformMean q (fun y => (g y)^p))^(2/p) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have he (g : ZMod q → ℝ) (hg : ∀ y, 0 ≤ g y) :
      (q:ℝ) * (uniformMean q (fun y => (g y)^p))^(2/p) =
      ((q:ℝ)^(1-2/p)) * (∑ y, (g y)^p)^(2/p) := by
    unfold uniformMean
    rw [Real.div_rpow (sum_nonneg fun y _ => Real.rpow_nonneg (hg y) _) hq.le,
      Real.rpow_sub hq, Real.rpow_one]
    ring
  constructor
  · intro h g hg
    rw [← pottsSingleSite_energy]
    apply (div_le_iff₀ hq).2
    rw [mul_comm, he g hg]
    exact h g hg
  · intro h g hg
    have H := h g hg
    rw [← pottsSingleSite_energy] at H
    have H' := (div_le_iff₀ hq).1 H
    rwa [mul_comm, he g hg] at H'

end CyclicBH
#print axioms CyclicBH.pottsSingleSite_apply
#print axioms CyclicBH.pottsSingleSite_energy
#print axioms CyclicBH.pottsSingleSiteHC_iff_variance
