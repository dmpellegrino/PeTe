import BoxC

namespace TypicalBH
open Real Finset

theorem gridC (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ G : Finset (BoxC n), G.card ≤ (⌈2*Real.pi/r⌉₊+1)^n ∧
      ∀ θ : BoxC n, ∃ φ ∈ G, ∀ i, |(θ i).val - (φ i).val| ≤ r := by
  classical
  let N := ⌈2*π/r⌉₊
  let grid : (Fin n → Fin (N+1)) → BoxC n := fun k i =>
    ⟨min ((k i).val * r) (2*π), le_min (by positivity) (by positivity), min_le_right _ _⟩
  refine ⟨univ.image grid, card_image_le.trans ?_, ?_⟩
  · simp [N]
  intro θ
  have hle (i : Fin n) : ⌊(θ i).val/r⌋₊ ≤ N :=
    (Nat.floor_mono (div_le_div_of_nonneg_right (θ i).property.2 hr.le)).trans
      (Nat.floor_le_ceil _)
  let k : Fin n → Fin (N+1) := fun i => ⟨⌊(θ i).val/r⌋₊, Nat.lt_succ_of_le (hle i)⟩
  refine ⟨grid k, mem_image_of_mem _ (mem_univ k), ?_⟩
  intro i
  have hlow : ((k i).val : ℝ) * r ≤ (θ i).val :=
    (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (θ i).property.1 hr.le))
  have hu : (θ i).val < (((k i).val : ℝ) + 1) * r :=
    (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  change |(θ i).val - min ((k i).val * r) (2*π)| ≤ r
  rw [min_eq_left (hlow.trans (θ i).property.2), abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith
#print axioms gridC
end TypicalBH

