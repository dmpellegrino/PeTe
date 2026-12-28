import APSS_GridOperatorBridge
import APSS_GridBilinearHeads
import APSS_GridHarmonic
open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

def gridMeanSum {d m n : ℕ} (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑ l ∈ Finset.range m, gridDelta y l*(∫ z, gridTopSum (l+1) (gridMatrixVector A e x z) ∂stdGaussianE d)

def gridDoubleWeight {m n : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  (∑ l ∈ Finset.range m, ∑ k ∈ Finset.range (min (l+1) n), ((k:ℝ)+1)*gridDelta x k*gridDelta y l) +
  (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (min k m),
    Real.sqrt (((k:ℝ)+1)*((l:ℝ)+1))*gridDelta x k*gridDelta y l)

theorem gridWeightedHead_sum {m : ℕ} (w : Fin m → ℝ) (F M : ℕ → ℝ)
    (S : ℕ → Finset ℕ) (g : ℕ → ℕ → ℝ) (B : ℝ)
    (h : ∀ l ∈ Finset.range m, Real.exp (-1)*F l ≤ M l+B*∑ k ∈ S l,g l k) :
    Real.exp (-1)*(∑ l ∈ Finset.range m,gridDelta w l*F l) ≤
      (∑ l ∈ Finset.range m,gridDelta w l*M l) +
      B*(∑ l ∈ Finset.range m,∑ k ∈ S l,g l k*gridDelta w l) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ l ∈ Finset.range m, gridDelta w l*(M l+B*∑ k ∈ S l,g l k) := by
      apply Finset.sum_le_sum
      intro l hl
      rw [show Real.exp (-1)*(gridDelta w l*F l) = gridDelta w l*(Real.exp (-1)*F l) by ring]
      exact mul_le_mul_of_nonneg_left (h l hl) (gridDelta_nonneg w l)
    _ = _ := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem gridGaussian_assembly {d m n N : ℕ} (hN : 0 < N) (hm : m ≤ N) (hn : n ≤ N)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e) {L K : ℝ}
    (hL : 1 ≤ L) (hK : 0 < K) (hD : (5:ℝ)*(N:ℝ) ≤ Real.exp L)
    (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    ∃ W : GSpace d → ℝ, Integrable W (stdGaussianE d) ∧ (∀ z, 0 ≤ W z) ∧
      (∫ z, W z ∂stdGaussianE d) ≤ gridVarianceConstant/2+7 ∧
      ∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
        (∀ j, gridLattice N (x j)) → (∀ i, gridLattice N (y i)) →
        (∀ j, |x j| ≤ 1) → (∀ i, |y i| ≤ 1) →
        ∀ z, Real.exp (-1)*|gridBilinear (fun i j => A i j*z (e (i,j))) x y| ≤
          gridMeanSum A e x y + gridMeanSum (fun j i => A i j) (fun ji => e (ji.2,ji.1)) y x +
            W z*K*L*gridDoubleWeight x y := by
  let et : Fin n × Fin m → Fin d := fun ji => e (ji.2,ji.1)
  have het : Function.Injective et := by
    intro a b hab
    have H := he hab
    exact Prod.ext (congrArg Prod.snd H) (congrArg Prod.fst H)
  obtain ⟨W,hWi,hWn,hWe,hfor,htrans⟩ := gridSimultaneousHeads hN hm hn A e et he het hL hK hD hcol
  refine ⟨W,hWi,hWn,hWe,?_⟩
  intro x y hx hy hxb hyb z
  let F := fun l => gridTopSum (l+1) (gridMatrixVector A e (gridTruncation x (l+1)) z)
  let T := fun k => gridTopSum (k+1) (gridMatrixVector (fun j i => A i j) et (gridTruncation y k) z)
  let MF := fun l => ∫ u, gridTopSum (l+1) (gridMatrixVector A e x u) ∂stdGaussianE d
  let MT := fun k => ∫ u, gridTopSum (k+1) (gridMatrixVector (fun j i => A i j) et y u) ∂stdGaussianE d
  let B := W z*K*L
  have hsf := gridWeightedHead_sum y F MF (fun l => Finset.range (min (l+1) n))
    (fun l k => ((k:ℝ)+1)*gridDelta x k) B (fun l hl =>
      hfor ⟨l,(Finset.mem_range.mp hl).trans_le hm⟩ x hx hxb (l+1) z)
  have hst := gridWeightedHead_sum x T MT (fun k => Finset.range (min k m))
    (fun k l => Real.sqrt (((k:ℝ)+1)*((l:ℝ)+1))*gridDelta y l) B (fun k hk =>
      htrans ⟨k,(Finset.mem_range.mp hk).trans_le hn⟩ y hy hyb k z)
  have hbf := gridGaussianBilinear_heads_le A e x y z
  change _ ≤ (∑ l ∈ Finset.range m, gridDelta y l*F l) +
    (∑ k ∈ Finset.range n, gridDelta x k*T k) at hbf
  have heq : gridDoubleWeight x y =
    (∑ l ∈ Finset.range m, ∑ k ∈ Finset.range (min (l+1) n), ((k:ℝ)+1)*gridDelta x k*gridDelta y l) +
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (min k m), Real.sqrt (((k:ℝ)+1)*((l:ℝ)+1))*gridDelta y l*gridDelta x k) := by
    unfold gridDoubleWeight
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  calc
    _ ≤ Real.exp (-1)*((∑ l ∈ Finset.range m, gridDelta y l*F l) +
      (∑ k ∈ Finset.range n, gridDelta x k*T k)) := mul_le_mul_of_nonneg_left hbf (by positivity)
    _ ≤ _ := by
      rw [mul_add,heq]
      change _ ≤ (∑ l ∈ Finset.range m, gridDelta y l*MF l) +
        (∑ k ∈ Finset.range n, gridDelta x k*MT k) + B*(_+_)
      linarith only [add_le_add hsf hst]

#print axioms gridWeightedHead_sum
#print axioms gridGaussian_assembly
end
end APSS
