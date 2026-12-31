import CyclicBH_V07

/-! Exponential envelopes of arbitrarily small base for the certified bound.
The threshold is independent of the dimension. -/

namespace CyclicBH
open Filter Topology

theorem eventualBoundByGeometric (q k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, bound q k d ≤ (1 + ε) ^ d := by
  have h := boundRoot q k
  have ht : ∀ᶠ d : ℕ in atTop, (bound q k d) ^ (1 / (d : ℝ)) < 1 + ε :=
    h (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with d hd hdpos
  have hB : 0 ≤ bound q k d := by unfold bound; positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hmul : (1 / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
  have H := Real.rpow_le_rpow (Real.rpow_nonneg hB _) hd.le hd'.le
  rw [← Real.rpow_mul hB, hmul, Real.rpow_one, Real.rpow_natCast] at H
  exact H

theorem uniformGeometricBH (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ n : ℕ, BH (cyc q) n d ((1 + ε) ^ d) := by
  obtain ⟨D, hD⟩ := eventually_atTop.1 (eventualBoundByGeometric q q hε)
  refine ⟨max D 1, ?_⟩
  intro d hd n
  have hdD : D ≤ d := (le_max_left D 1).trans hd
  have hd1 : 1 ≤ d := (le_max_right D 1).trans hd
  have hdpos : 0 < d := by omega
  intro a hs M hM hf
  have H := allDegrees q n d hdpos a hs M hM hf
  exact H.trans (Real.rpow_le_rpow (by unfold bound; positivity)
    (mul_le_mul_of_nonneg_right (hD d hdD) hM.le) (by positivity))

theorem uniformGeometricInteraction (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (n : ℕ) (f : (Fin n → ZMod q) → ℂ),
      (∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ d) →
      (∑ p, ‖fourier (cyc q) f p‖ ^ (2*(d : ℝ)/(d+1))) ^
        (2*(d : ℝ)/(d+1))⁻¹ ≤ (1 + ε) ^ d * ‖f‖ := by
  obtain ⟨D, hD⟩ := eventually_atTop.1 (eventualBoundByGeometric q q hε)
  refine ⟨max D 1, ?_⟩
  intro d hd n f hs
  have hdD : D ≤ d := (le_max_left D 1).trans hd
  have hd1 : 1 ≤ d := (le_max_right D 1).trans hd
  exact (cyclicInteraction q (by omega) f hs).trans
    (mul_le_mul_of_nonneg_right (hD d hdD) (norm_nonneg _))

theorem uniformGeometricTotalDegree (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (n : ℕ) (f : (Fin n → ZMod q) → ℂ),
      (∀ p, fourier (cyc q) f p ≠ 0 → ∑ i, (p i).val ≤ d) →
      (∑ p, ‖fourier (cyc q) f p‖ ^ (2*(d : ℝ)/(d+1))) ^
        (2*(d : ℝ)/(d+1))⁻¹ ≤ (1 + ε) ^ d * ‖f‖ := by
  obtain ⟨D, hD⟩ := eventually_atTop.1 (eventualBoundByGeometric q q hε)
  refine ⟨max D 1, ?_⟩
  intro d hd n f hs
  have hdD : D ≤ d := (le_max_left D 1).trans hd
  have hd1 : 1 ≤ d := (le_max_right D 1).trans hd
  exact (cyclicTotalDegree q (by omega) f hs).trans
    (mul_le_mul_of_nonneg_right (hD d hdD) (norm_nonneg _))

end CyclicBH

#print axioms CyclicBH.eventualBoundByGeometric
#print axioms CyclicBH.uniformGeometricBH
#print axioms CyclicBH.uniformGeometricInteraction
#print axioms CyclicBH.uniformGeometricTotalDegree
