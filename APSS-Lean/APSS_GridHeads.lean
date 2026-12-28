import APSS_GridExpectation
import APSS_GridSortedSum

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Centering commutes with subtraction of two integrable Gaussian functionals. -/
theorem gridCenteredIncrement_eq {d m n : ℕ} {b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (x y : Fin n → ℝ) {L : ℝ} (hL : 1 ≤ L) (hm : (m:ℝ) ≤ Real.exp L) (z : GSpace d) :
    gridCenteredIncrement b A e x y z =
      (gridGaussianF b A e y z - ∫ u, gridGaussianF b A e y u ∂stdGaussianE d) -
      (gridGaussianF b A e x z - ∫ u, gridGaussianF b A e x u ∂stdGaussianE d) := by
  change (gridGaussianF b A e y z-gridGaussianF b A e x z) -
      (∫ u, gridGaussianF b A e y u-gridGaussianF b A e x u ∂stdGaussianE d) = _
  rw [integral_sub (gridGaussianF_integrable hb A e he y hL hm) (gridGaussianF_integrable hb A e he x hL hm)]
  ring

/-- Summing the centered adjacent increments gives the centered head functional. -/
theorem gridCentered_telescoping {d m n : ℕ} {b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (w : Fin n → ℝ) {L : ℝ} (hL : 1 ≤ L) (hm : (m:ℝ) ≤ Real.exp L) (R : ℕ) (z : GSpace d) :
    gridGaussianF b A e (gridTruncation w R) z -
      (∫ u, gridGaussianF b A e (gridTruncation w R) u ∂stdGaussianE d) =
      ∑ r ∈ Finset.range R, gridCenteredIncrement b A e (gridTruncation w r) (gridTruncation w (r+1)) z := by
  induction R with
  | zero => simp [gridTruncation_zero,gridGaussianF_zero]
  | succ R ih =>
    rw [Finset.sum_range_succ,← ih,gridCenteredIncrement_eq hb A e he _ _ hL hm]
    ring

/-- Weighted increment sums can be stopped at the dimension. -/
theorem gridDelta_sum_stop {n : ℕ} (w : Fin n → ℝ) (f : ℕ → ℝ) (R : ℕ) :
    (∑ r ∈ Finset.range R, f r*gridDelta w r) =
      ∑ r ∈ Finset.range (min R n), f r*gridDelta w r := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.min_le_left _ _))
  intro r hr hn
  have h : n ≤ r := by
    have hr' := Finset.mem_range.mp hr
    have hn' : ¬ r < min R n := by simpa using hn
    omega
  rw [gridDelta,gridMagnitude_zero_tail w h,gridMagnitude_zero_tail w (by omega : n ≤ r+1),sub_self,mul_zero]

/-- The exact head inequality for an arbitrary deterministic weight on the increments. -/
theorem gridHead_bound {d m n : ℕ} {b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (w : Fin n → ℝ) {L : ℝ} (hL : 1 ≤ L) (hm : (m:ℝ) ≤ Real.exp L)
    (R : ℕ) (z : GSpace d) (B : ℝ) (f : ℕ → ℝ)
    (hinc : ∀ r, |gridCenteredIncrement b A e (gridTruncation w r) (gridTruncation w (r+1)) z| ≤
      B*(f r*gridDelta w r)) :
    Real.exp (-1)*gridTopSum b (gridMatrixVector A e (gridTruncation w R) z) ≤
      (∫ u, gridTopSum b (gridMatrixVector A e w u) ∂stdGaussianE d) +
        B*∑ r ∈ Finset.range (min R n), f r*gridDelta w r := by
  have hmean := gridGaussianF_expectation_le_top hb A e he (gridTruncation w R) w
    (gridTruncation_abs_le w R) hL hm
  have htel := gridCentered_telescoping hb A e he w hL hm R z
  have hS : (∑ r ∈ Finset.range R, gridCenteredIncrement b A e (gridTruncation w r) (gridTruncation w (r+1)) z) ≤
      B*∑ r ∈ Finset.range (min R n), f r*gridDelta w r := by
    rw [← gridDelta_sum_stop w f R,Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => (le_abs_self _).trans (hinc r))
  have H := (gridAverageMax_comparison hb (gridMatrixVector A e (gridTruncation w R) z)).1
  change _ ≤ gridGaussianF b A e (gridTruncation w R) z at H
  exact H.trans (by linarith)

/-- Lemma of truncated vectors: the original and transposed directions share
one nonnegative integrable envelope. The mesh size and logarithmic bound
are explicit. -/
theorem gridSimultaneousHeads {d m n N : ℕ} (hN : 0 < N) (hm : m ≤ N) (hn : n ≤ N)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (et : Fin n × Fin m → Fin d)
    (he : Function.Injective e) (het : Function.Injective et) {L K : ℝ}
    (hL : 1 ≤ L) (hK : 0 < K) (hD : (5:ℝ)*(N:ℝ) ≤ Real.exp L)
    (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    ∃ W : GSpace d → ℝ, Integrable W (stdGaussianE d) ∧ (∀ z, 0 ≤ W z) ∧
      (∫ z, W z ∂stdGaussianE d) ≤ gridVarianceConstant/2+7 ∧
      (∀ b : Fin N, ∀ w : Fin n → ℝ, (∀ i, gridLattice N (w i)) → (∀ i, |w i| ≤ 1) →
        ∀ R z, Real.exp (-1)*gridTopSum (b.val+1) (gridMatrixVector A e (gridTruncation w R) z) ≤
          (∫ u, gridTopSum (b.val+1) (gridMatrixVector A e w u) ∂stdGaussianE d) +
            W z*K*L*∑ r ∈ Finset.range (min R n), ((r:ℝ)+1)*gridDelta w r) ∧
      (∀ b : Fin N, ∀ w : Fin m → ℝ, (∀ i, gridLattice N (w i)) → (∀ i, |w i| ≤ 1) →
        ∀ R z, Real.exp (-1)*gridTopSum (b.val+1) (gridMatrixVector (fun j i => A i j) et
          (gridTruncation w R) z) ≤
          (∫ u, gridTopSum (b.val+1) (gridMatrixVector (fun j i => A i j) et w u) ∂stdGaussianE d) +
            W z*K*L*∑ r ∈ Finset.range (min R m), Real.sqrt (((b.val:ℝ)+1)*((r:ℝ)+1))*gridDelta w r) := by
  obtain ⟨W,hWi,hWn,hWe,hfor,htrans⟩ := gridSimultaneousIncrements hN hm hn A e et he het hL hK hD hcol
  have hm' : (m:ℝ) ≤ Real.exp L := by
    have H : (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast hm
    linarith
  have hn' : (n:ℝ) ≤ Real.exp L := by
    have H : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨W,hWi,hWn,hWe,?_,?_⟩
  · intro b w hw hb R z
    apply gridHead_bound (Nat.succ_pos b.val) A e he w hL hm' R z (W z*K*L)
      (fun r => (r:ℝ)+1)
    intro r
    have H := hfor b w hw hb r z
    convert H using 1 <;> ring
  · intro b w hw hb R z
    apply gridHead_bound (Nat.succ_pos b.val) (fun j i => A i j) et het w hL hn' R z (W z*K*L)
      (fun r => Real.sqrt (((b.val:ℝ)+1)*((r:ℝ)+1)))
    intro r
    have H := htrans b w hw hb r z
    convert H using 1 <;> ring

#print axioms gridCenteredIncrement_eq
#print axioms gridCentered_telescoping
#print axioms gridDelta_sum_stop
#print axioms gridHead_bound
#print axioms gridSimultaneousHeads
end
end APSS
