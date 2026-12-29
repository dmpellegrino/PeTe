import ChainBase
import IncrementTail
import ChainNumbers

namespace TypicalBH
open Real MeasureTheory Radial

theorem chainStep {d : ℕ} (m : ℕ) {r L : ℝ} (ha : 0 < meshFactor m d)
    (hr : 0 < r) (hd : (d:ℝ) ≤ L) (hl : 1 ≤ L)
    (hc : (((⌈2*π/r⌉₊+1)^d : ℕ):ℝ) ≤ exp L) (k : ℕ) (G : ℕ → Finset (BoxC d))
    (hg : ∀ j : ℕ, (G j).card ≤ (⌈2*π/(r*(1/2:ℝ)^j)⌉₊+1)^d) :
    (gaussian (Coeff (full m (d+1)))).real {a | ∃ θ ∈ G k, ∃ φ ∈ G (k+1),
      (∀ i, |(φ i).val - (θ i).val| ≤ 2*r*(1/2:ℝ)^k) ∧
      8*meshFactor m d*r*√L*(3/4:ℝ)^k < ‖boxField φ a - boxField θ a‖} ≤
        exp (-L)*(1/2:ℝ)^k := by
  let μ := gaussian (Coeff (full m (d+1)))
  let t := 4*√L*(3/2:ℝ)^k
  let R := 2*r*(1/2:ℝ)^k
  let E := fun θ φ : BoxC d => {a : Coeff (full m (d+1)) |
    (∀ i, |(φ i).val - (θ i).val| ≤ R) ∧
    8*meshFactor m d*r*√L*(3/4:ℝ)^k < ‖boxField φ a - boxField θ a‖}
  have bound (θ φ : BoxC d) : μ.real (E θ φ) ≤ exp (-(t^2)) := by
    by_cases h : ∀ i, |(φ i).val - (θ i).val| ≤ R
    · have hv := nearVariance m φ θ h
      have hs : 0 < meshFactor m d * R := by unfold R; positivity
      have hu := incrementTail m φ θ hs (show 0 ≤ t by unfold t; positivity) hv
      have eq : meshFactor m d * R * t = 8*meshFactor m d*r*√L*(3/4:ℝ)^k := by
        unfold R t
        rw [show (3/4:ℝ) = 1/2 * (3/2) by norm_num, mul_pow]
        ring
      rw [eq] at hu
      exact (measureReal_mono (μ := μ) (fun _ ha => ha.2 : E θ φ ⊆ _)).trans hu
    · simp [E, h, (exp_pos _).le]
  have h0 := finiteUnionC (μ := μ) (G k)
    (fun θ => {a | ∃ φ ∈ G (k+1), a ∈ E θ φ})
    (fun θ _ => finiteUnionC (μ := μ) (G (k+1)) (E θ) (fun φ _ => bound θ φ))
  rw [← mul_assoc] at h0
  refine h0.trans (le_trans ?_ (chainNumbers hr hd hl hc k))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr (hg k)) (Nat.cast_le.mpr (hg (k+1)))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (exp_pos _).le

#print axioms chainStep
end TypicalBH

