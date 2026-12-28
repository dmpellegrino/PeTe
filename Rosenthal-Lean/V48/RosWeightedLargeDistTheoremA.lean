import RosWeightedLargeDistFields
import RosWeightedFrameComplex
import RosWeightedCheck
open scoped ENNReal
open RosWeighted

noncomputable section

/-- The quantitative lower bound, with a constant depending only on p, and all
four upper bounds, with a common constant depending on p and epsilon. -/
def RosenthalV48TheoremAStatement (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ (n N : ℕ) (w : Fin n → ℝ) (d : ℝ),
    0 < n → 1 ≤ d → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
    (Fits p (K:=ℝ) w d N ∨ Fits p (K:=ℂ) w d N ∨ FitsY p (K:=ℝ) w d N ∨ FitsY p (K:=ℂ) w d N) →
    c*F p w d ≤ (N:ℝ)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
    (∀ d : ℝ, (2:ℝ)^(1/p.toReal)+ε ≤ d →
      (∃ N : ℕ, (N:ℝ) ≤ B*F p w d ∧ Fits p (K:=ℝ) w d N) ∧
      (∃ N : ℕ, (N:ℝ) ≤ B*F p w d ∧ Fits p (K:=ℂ) w d N)) ∧
    (∀ e : ℝ, 1+ε ≤ e →
      (∃ N : ℕ, (N:ℝ) ≤ B*F p w e ∧ FitsY p (K:=ℝ) w e N) ∧
      (∃ N : ℕ, (N:ℝ) ≤ B*F p w e ∧ FitsY p (K:=ℂ) w e N)))

theorem RosenthalV48TheoremA_of_frame (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hframe : EuclideanFrame p.toReal ℝ A C) :
    RosenthalV48TheoremAStatement p := by
  constructor
  · exact RosenthalV48TheoremA_lower p hp
  · intro ε hε
    obtain ⟨BR,hBR,hReal⟩ := theoremA_upper_real_of_frame p hp A C hA hC hframe ε hε
    let C' := (2:ℝ)^p.toReal*2*C
    have hC' : 0 ≤ C' := by dsimp [C']; positivity
    have hframe' := frame_complexification p.toReal A C hp hC hframe
    obtain ⟨BC,hBC,hComplex⟩ := theoremA_upper_complex_of_frame p hp A C' hA hC' hframe' ε hε
    let B := max BR BC
    refine ⟨B,hBR.trans_le (le_max_left _ _),?_⟩
    intro n hn w hw hw1 hm
    have hR := hReal n hn w hw hw1
    have hC := hComplex n hn w hw hw1
    have hD0 : 0 < (2:ℝ)^(1/p.toReal) := Real.rpow_pos_of_pos (by norm_num) _
    constructor
    · intro d hd
      have hF : 0 ≤ F p w d := (Nat.cast_nonneg n).trans (F_nonneg p w hw d (by linarith))
      obtain ⟨NR,hNR,hXR⟩ := hR.1 d hd
      obtain ⟨NC,hNC,hXC⟩ := hC.1 d hd
      exact ⟨⟨NR,hNR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hF),hXR⟩,
        ⟨NC,hNC.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hF),hXC⟩⟩
    · intro e he
      have hF : 0 ≤ F p w e := (Nat.cast_nonneg n).trans (F_nonneg p w hw e (by linarith))
      obtain ⟨NR,hNR,hYR⟩ := hR.2 e he
      obtain ⟨NC,hNC,hYC⟩ := hC.2 e he
      exact ⟨⟨NR,hNR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hF),hYR⟩,
        ⟨NC,hNC.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hF),hYC⟩⟩

#print axioms RosenthalV48TheoremA_of_frame
end
