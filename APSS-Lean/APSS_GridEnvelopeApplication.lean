import APSS_GridSimultaneous

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

def gridMatrixVector {d m n : ℕ} (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d)
    (w : Fin n → ℝ) (z : GSpace d) : Fin m → ℝ :=
  fun i => ∑ j, A i j*w j*z (e (i,j))

def gridGaussianF {d m n : ℕ} (b : ℕ) (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d)
    (w : Fin n → ℝ) (z : GSpace d) : ℝ :=
  gridAverageMax (b := b) (gridMatrixVector A e w z)

theorem gridAverageMax_zero {m b : ℕ} : gridAverageMax (b := b) (0 : Fin m → ℝ) = 0 := by
  have H (S : Finset (Fin m)) : absMaxOn S (0 : Fin m → ℝ) = 0 :=
    le_antisymm (absMaxOn_le _ _ le_rfl (fun i _ => by simp)) (absMaxOn_nonneg _ _)
  simp [gridAverageMax,blockMaxSum,H]

theorem gridGaussianF_zero {d m n : ℕ} (b : ℕ) (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) : gridGaussianF b A e 0 = 0 := by
  funext z
  unfold gridGaussianF
  have H : gridMatrixVector A e 0 z = 0 := by funext i; simp [gridMatrixVector]
  rw [H,gridAverageMax_zero]
  rfl

theorem gridGaussianF_integrable {d m n : ℕ} {b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (w : Fin n → ℝ) {L : ℝ} (hL : 1 ≤ L) (hsize : (m:ℝ) ≤ Real.exp L) :
    Integrable (gridGaussianF b A e w) (stdGaussianE d) := by
  have H := gaussian_grid_averaged_increment_subgaussian hb A 0 w e he hL hsize
  change HasSubgaussianMGF (fun z => (gridGaussianF b A e w z-gridGaussianF b A e 0 z) -
    ∫ u, (gridGaussianF b A e w u-gridGaussianF b A e 0 u) ∂stdGaussianE d) _ _ at H
  rw [gridGaussianF_zero] at H
  simp only [Pi.zero_apply,sub_zero] at H
  exact (H.integrable.add (integrable_const (∫ u, gridGaussianF b A e w u ∂stdGaussianE d))).congr
    (Filter.Eventually.of_forall (fun z => by dsimp; ring))

theorem gridCenteredIncrement_self {d m n : ℕ} (b : ℕ) (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (w : Fin n → ℝ) (z : GSpace d) :
    gridCenteredIncrement b A e w w z = 0 := by
  simp [gridCenteredIncrement]

theorem gridTruncation_eq_of_delta_zero {d : ℕ} (w : Fin d → ℝ) (r : ℕ)
    (h : gridDelta w r = 0) : gridTruncation w (r+1) = gridTruncation w r := by
  funext i
  apply sub_eq_zero.mp
  rw [gridTruncation_increment,h]
  split <;> simp

theorem gridAllTests_mem_forward {N m n : ℕ} (hN : 0 < N) (b : Fin N)
    (w : Fin n → ℝ) (hw : ∀ i, gridLattice N (w i)) (hb : ∀ i, |w i| ≤ 1)
    {r : ℕ} (hr : r < n) (hδ : 0 < gridDelta w r) :
    (Sum.inl (b,gridIncrementData w r) : GridTest N m n) ∈ gridAllTests N m n r := by
  classical
  rw [gridAllTests,Finset.mem_disjSum]
  left
  refine ⟨_,?_,rfl⟩
  rw [gridDirectionTests,if_pos hr,Finset.mem_product]
  exact ⟨Finset.mem_univ _,gridIncrementFamily_mem hN w hw hb hδ⟩

theorem gridAllTests_mem_transpose {N m n : ℕ} (hN : 0 < N) (b : Fin N)
    (w : Fin m → ℝ) (hw : ∀ i, gridLattice N (w i)) (hb : ∀ i, |w i| ≤ 1)
    {r : ℕ} (hr : r < m) (hδ : 0 < gridDelta w r) :
    (Sum.inr (b,gridIncrementData w r) : GridTest N m n) ∈ gridAllTests N m n r := by
  classical
  rw [gridAllTests,Finset.mem_disjSum]
  right
  refine ⟨_,?_,rfl⟩
  rw [gridDirectionTests,if_pos hr,Finset.mem_product]
  exact ⟨Finset.mem_univ _,gridIncrementFamily_mem hN w hw hb hδ⟩

/-- Unnormalized increment bounds for every original vector and level, including
ties and levels after the entire vector has been recovered. -/
theorem gridSimultaneousIncrements {d m n N : ℕ} (hN : 0 < N) (hm : m ≤ N) (hn : n ≤ N)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (et : Fin n × Fin m → Fin d)
    (he : Function.Injective e) (het : Function.Injective et) {L K : ℝ}
    (hL : 1 ≤ L) (hK : 0 < K) (hD : (5:ℝ)*(N:ℝ) ≤ Real.exp L)
    (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    ∃ W : GSpace d → ℝ, Integrable W (stdGaussianE d) ∧ (∀ z, 0 ≤ W z) ∧
      (∫ z, W z ∂stdGaussianE d) ≤ gridVarianceConstant/2+7 ∧
      (∀ b : Fin N, ∀ w : Fin n → ℝ, (∀ i, gridLattice N (w i)) → (∀ i, |w i| ≤ 1) →
        ∀ r z, |gridCenteredIncrement (b.val+1) A e (gridTruncation w r) (gridTruncation w (r+1)) z| ≤
          W z*(K*((r:ℝ)+1)*L*gridDelta w r)) ∧
      (∀ b : Fin N, ∀ w : Fin m → ℝ, (∀ i, gridLattice N (w i)) → (∀ i, |w i| ≤ 1) →
        ∀ r z, |gridCenteredIncrement (b.val+1) (fun j i => A i j) et
          (gridTruncation w r) (gridTruncation w (r+1)) z| ≤
          W z*(K*Real.sqrt (((b.val:ℝ)+1)*((r:ℝ)+1))*L*gridDelta w r)) := by
  obtain ⟨W,hWi,hWn,hWe,hW⟩ := gridSimultaneousEnvelope hN hm hn A e et he het hL hK hD hcol
  refine ⟨W,hWi,hWn,hWe,?_,?_⟩
  · intro b w hw hb r z
    by_cases hδ : 0 < gridDelta w r
    · have hr : r < n := by
        by_contra! H
        have h := gridMagnitude_zero_tail w H
        have h' := gridMagnitude_zero_tail w (show n ≤ r+1 by omega)
        simp [gridDelta,h,h'] at hδ
      let rr : Fin N := ⟨r,hr.trans_le hn⟩
      have H := hW rr _ (gridAllTests_mem_forward (m := m) hN b w hw hb hr hδ) z
      change |gridCenteredIncrement (b.val+1) A e (gridTruncation w r) (gridTruncation w (r+1)) z /
        (K*((r:ℝ)+1)*L*gridDelta w r)| ≤ W z at H
      rw [abs_div,abs_of_pos (by positivity : 0 < K*((r:ℝ)+1)*L*gridDelta w r)] at H
      exact (div_le_iff₀ (by positivity)).mp H
    · have hd : gridDelta w r = 0 := le_antisymm (le_of_not_gt hδ) (gridDelta_nonneg w r)
      rw [gridTruncation_eq_of_delta_zero w r hd,gridCenteredIncrement_self,abs_zero,hd,mul_zero,mul_zero]
  · intro b w hw hb r z
    by_cases hδ : 0 < gridDelta w r
    · have hr : r < m := by
        by_contra! H
        have h := gridMagnitude_zero_tail w H
        have h' := gridMagnitude_zero_tail w (show m ≤ r+1 by omega)
        simp [gridDelta,h,h'] at hδ
      let rr : Fin N := ⟨r,hr.trans_le hm⟩
      have H := hW rr _ (gridAllTests_mem_transpose (n := n) hN b w hw hb hr hδ) z
      change |gridCenteredIncrement (b.val+1) (fun j i => A i j) et (gridTruncation w r) (gridTruncation w (r+1)) z /
        (K*Real.sqrt (((b.val+1:ℕ):ℝ)*((r:ℝ)+1))*L*gridDelta w r)| ≤ W z at H
      push_cast at H
      rw [abs_div,abs_of_pos (by positivity : 0 < K*Real.sqrt (((b.val:ℝ)+1)*((r:ℝ)+1))*L*gridDelta w r)] at H
      exact (div_le_iff₀ (by positivity)).mp H
    · have hd : gridDelta w r = 0 := le_antisymm (le_of_not_gt hδ) (gridDelta_nonneg w r)
      rw [gridTruncation_eq_of_delta_zero w r hd,gridCenteredIncrement_self,abs_zero,hd,mul_zero,mul_zero]

#print axioms gridAverageMax_zero
#print axioms gridGaussianF_zero
#print axioms gridGaussianF_integrable
#print axioms gridCenteredIncrement_self
#print axioms gridTruncation_eq_of_delta_zero
#print axioms gridAllTests_mem_forward
#print axioms gridAllTests_mem_transpose
#print axioms gridSimultaneousIncrements
end
end APSS
