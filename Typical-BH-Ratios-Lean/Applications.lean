import Ratios
import SlepianCov
import GeometricBrascampLieb.RankOneInequality

namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Filter Topology
open Radial Torus TypicalBH.Frame
variable {n : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]

omit [Nonempty ↥Λ] in
theorem geometricBL : GeometricInput Λ := by
  intro T c hc hn hq f hf
  exact GeometricBrascampLieb.complex_lintegral_prod_le_of_norm_sq T c hc hn hq f hf

/-- Equation (4.5) for every nonempty finite support. -/
theorem centeredSmallBall {s : ℝ} (hs : 0 < s) :
    (gaussian (Coeff Λ)).real {a | supDisc Λ (coeffs a)^2 ≤ s^2 * Λ.card} ≤
      exp (-(Λ.card : ℝ) * exp (-(s^2))) :=
  centeredBL Λ (geometricBL Λ) hs

theorem translatedGrid {s : ℝ} (hs : 0 < s)
    (b : Grid n (gridSize Λ) → ℂ)
    (E : Set (Coeff Λ)) (hm : MeasurableSet E)
    (he : ∀ a ∈ E, ∀ z, ‖analysisMap Λ z a + b z‖ ≤ s) :
    (gaussian (Coeff Λ)).real E ≤ (1 - exp (-(s^2))) ^ Λ.card :=
  shiftedGrid Λ (geometricBL Λ) hs b E hm he

/-- The centered estimate of Case 4 and (5.2). -/
theorem moderateTail {m : ℕ} (hm : 0 < m) (hn : 3 ≤ Λ.card) {ε : ℝ} (he : 0 < ε) :
    sphereTail Λ m ε ≤ 2 * exp (-(Λ.card : ℝ) *
      exp (-(2 * (Λ.card : ℝ)^(1/(m:ℝ)) / ε^2))) := by
  apply centeredTransfer hm hn he
  have hp : 0 < (Λ.card : ℝ) := by exact_mod_cast (show 0 < Λ.card by omega)
  have hs : 0 < 2 * (Λ.card : ℝ)^(1/(m:ℝ)) / ε^2 := by positivity
  have h := centeredSmallBall Λ (sqrt_pos.mpr hs)
  rw [sq_sqrt hs.le] at h
  exact h

theorem theoremBFromLarge {d : ℕ → ℕ} (L : ∀ j, Finset (Fin (d j) → ℕ))
    [∀ j, Nonempty ↥(L j)]
    (large : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      let D := ((L m).card:ℝ)^(1/(m:ℝ))
      1710 ≤ D →
      (gaussian (Coeff (L m))).real {a | ε < ratio m (coeffs a)} ≤
        4 * exp (-(D/1710 * (4:ℝ)^m))) :
    Tendsto (fun j => (L j).card) atTop atTop ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j => sphereTail (L j) j ε) atTop (𝓝 0) := by
  exact theoremBReduction L (fun j => geometricBL (L j)) large

#print axioms centeredSmallBall
#print axioms translatedGrid
#print axioms moderateTail
#print axioms theoremBFromLarge
end TypicalBH

