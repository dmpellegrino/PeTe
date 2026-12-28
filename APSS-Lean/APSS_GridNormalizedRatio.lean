import APSS_GridCommonEnvelope

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

def gridVarianceConstant : ℝ := 128*(Real.exp 1)^2

/-- Normalization by a positive deterministic bound. -/
theorem gridNormalizeMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} {a C t : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (ht : 0 < t)
    (hX : HasSubgaussianMGF X c μ) (hc : (c:ℝ) ≤ C*a^2/t) :
    HasSubgaussianMGF (fun x => X x/a) ⟨C/t,by positivity⟩ μ := by
  have H := hX.const_mul (1/a)
  refine (subgaussian_parameter_mono H ?_).congr ?_
  · apply NNReal.coe_le_coe.mp
    change (1/a)^2*(c:ℝ) ≤ C/t
    calc
      _ ≤ (1/a)^2*(C*a^2/t) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = _ := by field_simp
  · filter_upwards [] with x
    ring

/-- The centered increment as a function of the preceding and following vectors. -/
def gridCenteredIncrement {d m n : ℕ} (b : ℕ) (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (x y : Fin n → ℝ) (z : GSpace d) : ℝ :=
  let V := fun u : GSpace d =>
    gridAverageMax (b := b) (fun i => ∑ j, A i j*y j*u (e (i,j))) -
    gridAverageMax (b := b) (fun i => ∑ j, A i j*x j*u (e (i,j)))
  V z - ∫ u, V u ∂stdGaussianE d

def gridForwardRatio {d m n : ℕ} (b r : ℕ) (L K : ℝ) (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (a : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (z : GSpace d) : ℝ :=
  gridCenteredIncrement b A e a.2.1 a.2.2 z / (K*((r:ℝ)+1)*L*a.1)

def gridTransposeRatio {d m n : ℕ} (b r : ℕ) (L K : ℝ) (A : Fin m → Fin n → ℝ)
    (e : Fin n × Fin m → Fin d) (a : ℝ × (Fin m → ℝ) × (Fin m → ℝ)) (z : GSpace d) : ℝ :=
  gridCenteredIncrement b (fun j i => A i j) e a.2.1 a.2.2 z /
    (K*Real.sqrt ((b:ℝ)*((r:ℝ)+1))*L*a.1)

theorem gridForwardRatio_subgaussian {d m n : ℕ} {b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (w : Fin n → ℝ) (e : Fin m × Fin n → Fin d)
    (he : Function.Injective e) (r : ℕ) {L K : ℝ}
    (hL : 1 ≤ L) (hK : 0 < K) (hsize : (m:ℝ) ≤ Real.exp L)
    (hδ : 0 < gridDelta w r) (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    HasSubgaussianMGF (gridForwardRatio b r L K A e (gridIncrementData w r))
      ⟨gridVarianceConstant/(((r:ℝ)+1)*L),by unfold gridVarianceConstant; positivity⟩ (stdGaussianE d) := by
  have H := gaussian_grid_truncation_forward hb A w e he r hL hsize hcol
  have ht : 0 < ((r:ℝ)+1)*L := by positivity
  unfold gridForwardRatio gridIncrementData
  apply gridNormalizeMGF (a := K*((r:ℝ)+1)*L*gridDelta w r) (by positivity)
    (by unfold gridVarianceConstant; positivity) ht H
  change 128*(Real.exp 1)^2*L*K^2*((r+1:ℕ):ℝ)*(gridDelta w r)^2 ≤ _
  unfold gridVarianceConstant
  push_cast
  apply le_of_eq
  field_simp

theorem gridTransposeRatio_subgaussian {d m n : ℕ} {b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (e : Fin n × Fin m → Fin d)
    (he : Function.Injective e) (r : ℕ) {L K : ℝ}
    (hL : 1 ≤ L) (hK : 0 < K) (hsize : (n:ℝ) ≤ Real.exp L)
    (hδ : 0 < gridDelta w r) (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    HasSubgaussianMGF (gridTransposeRatio b r L K A e (gridIncrementData w r))
      ⟨gridVarianceConstant/(((r:ℝ)+1)*L),by unfold gridVarianceConstant; positivity⟩ (stdGaussianE d) := by
  have H := gaussian_grid_truncation_transpose hb A w e he r hL hsize hcol
  have ht : 0 < ((r:ℝ)+1)*L := by positivity
  unfold gridTransposeRatio gridIncrementData
  apply gridNormalizeMGF (a := K*Real.sqrt ((b:ℝ)*((r:ℝ)+1))*L*gridDelta w r) (by positivity)
    (by unfold gridVarianceConstant; positivity) ht H
  change 128*(Real.exp 1)^2*L*(b:ℝ)*K^2*(gridDelta w r)^2 ≤ _
  unfold gridVarianceConstant
  apply le_of_eq
  have hs : (Real.sqrt ((b:ℝ)*((r:ℝ)+1)))^2 = (b:ℝ)*((r:ℝ)+1) := Real.sq_sqrt (by positivity)
  rw [mul_pow,mul_pow,mul_pow,hs]
  field_simp

#print axioms gridNormalizeMGF
#print axioms gridForwardRatio_subgaussian
#print axioms gridTransposeRatio_subgaussian
end
end APSS
