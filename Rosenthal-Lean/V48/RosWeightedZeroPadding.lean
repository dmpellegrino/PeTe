import RosWeightedLargeSeries
open Finset
namespace RosWeighted
noncomputable section

def padZero {J : ℕ} (f : Fin J → ℝ) (j : ℕ) : ℝ := if h : j < J then f ⟨j,h⟩ else 0

@[simp] theorem padZero_fin {J : ℕ} (f : Fin J → ℝ) (j : Fin J) :
    padZero f j.val = f j := by simp [padZero,j.isLt]

theorem padZero_nonneg {J : ℕ} (f : Fin J → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) :
    0 ≤ padZero f j := by
  unfold padZero; split <;> first | apply hf | exact le_rfl

theorem padZero_antitone {J : ℕ} (f : Fin J → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hm : Antitone f) : Antitone (padZero f) := by
  intro i j hij
  by_cases hj : j < J
  · have hi : i < J := lt_of_le_of_lt hij hj
    simp only [padZero,dif_pos hi,dif_pos hj]
    exact hm hij
  · rw [padZero,dif_neg hj]
    exact padZero_nonneg f hf i

theorem padZero_sum {J K : ℕ} (f : Fin J → ℝ) (h : J ≤ K) :
    ∑ j ∈ range K, padZero f j = ∑ j, f j := by
  calc
    _ = ∑ j ∈ range J, padZero f j := (sum_subset (range_mono h) (fun j hj hnj => by
      simp [padZero,show ¬j < J from fun hlt => hnj (mem_range.mpr hlt)])).symm
    _ = ∑ j : Fin J, padZero f j.val := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = _ := by simp

theorem padZero_rpow {J : ℕ} (f : Fin J → ℝ) (a : ℝ) (ha : a ≠ 0) (j : ℕ) :
    (padZero f j)^a = padZero (fun i => (f i)^a) j := by
  by_cases hj : j < J <;> simp [padZero,hj,Real.zero_rpow ha]

theorem padZero_mul {J : ℕ} (f g : Fin J → ℝ) (j : ℕ) :
    padZero f j * padZero g j = padZero (fun i => f i*g i) j := by
  by_cases hj : j < J <;> simp [padZero,hj]

/-- Coercing padded tails back into the original finite index set. -/
theorem padZero_tail {J K : ℕ} (f : Fin J → ℝ) (h : J ≤ K) (a : ℕ) :
    ∑ j ∈ Ico a K, padZero f j = ∑ j : Fin J, if j.val < a then 0 else f j := by
  have he : Ico a K = (range K).filter (fun j => a ≤ j) := by ext j; simp [and_comm]
  rw [he,sum_filter]
  have hfun : ∀ j : ℕ, (if a ≤ j then padZero f j else 0) =
      padZero (fun i => if i.val < a then 0 else f i) j := by
    intro j
    by_cases hj : j < J
    · by_cases ha : a ≤ j
      · simp [padZero,hj,ha,not_lt.mpr ha]
      · simp [padZero,hj,ha,not_le.mp ha]
    · simp [padZero,hj]
  simp_rw [hfun]
  exact padZero_sum _ h

end
end RosWeighted
