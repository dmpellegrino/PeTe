import RosWeightedLargeDistFinal
import RosWeightedCostScale
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]

/-- Uniform dimension upper bounds for all prescribed distortions above the respective thresholds. -/
theorem theoremA_upper_uniform (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (beta : ℝ) (hbeta : 0 < beta) (phaseOK : K → Prop)
    (hsampling : SamplingApproximation p.toReal beta phaseOK)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hframe : EuclideanFrame p.toReal K A C)
    (d₀ e₀ : ℝ) (hd₀ : (2:ℝ)^(1/p.toReal) < d₀) (he₀ : 1 < e₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      (∀ d : ℝ, d₀ ≤ d → ∃ N : ℕ, (N:ℝ) ≤ B*F p w d ∧ Fits p (K:=K) w d N) ∧
      (∀ e : ℝ, e₀ ≤ e → ∃ N : ℕ, (N:ℝ) ≤ B*F p w e ∧ FitsY p (K:=K) w e N) := by
  obtain ⟨B₁,hB₁,hnear⟩ := near_upper_prescribed p hp beta hbeta phaseOK hsampling A C hA hC hframe d₀ e₀ hd₀ he₀
  obtain ⟨B₂,D,hB₂,hD,hlarge⟩ := large_dist_upper p hp beta hbeta phaseOK hsampling A C hA hC hframe
  let L := max 1 D
  have hL : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hDL : D ≤ L := le_max_right _ _
  let f := L^(2*p.toReal)
  have hf : 0 < f := Real.rpow_pos_of_pos hL0 _
  let B := (B₁+B₂)*f
  have hd₀1 : 1 ≤ d₀ := (Real.one_le_rpow (by norm_num)
    (div_nonneg zero_le_one (by linarith : 0 ≤ p.toReal))).trans hd₀.le
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro n hn w hw hw1
  have hBig (d : ℝ) (hd : L ≤ d) : ∃ N : ℕ, (N:ℝ) ≤ B*F p w d ∧
      Fits p (K:=K) w d N ∧ FitsY p (K:=K) w d N := by
    let t := d/L
    have ht : 1 ≤ t := (le_div_iff₀ hL0).2 (by simpa using hd)
    obtain ⟨N,hN,hX,hY⟩ := hlarge n hn w hw hw1 t ht
    have hLt : L*t=d := by dsimp [t]; field_simp
    have hDt : D*t ≤ d := (mul_le_mul_of_nonneg_right hDL (by linarith : 0 ≤ t)).trans_eq hLt
    have hF := F_scale p hp w hw t L (by linarith) hL
    rw [hLt] at hF
    have hF0 : 0 ≤ F p w d := (Nat.cast_nonneg n).trans (F_nonneg p w hw d (by linarith))
    refine ⟨N,hN.trans (?_),fits_increase p w hDt hX,fitsY_increase p w hDt hY⟩
    exact (mul_le_mul_of_nonneg_left hF hB₂.le).trans (by dsimp [B,f]; nlinarith [mul_nonneg (mul_nonneg hB₁.le hf.le) hF0])
  have hSmall (d : ℝ) (hd : 1 ≤ d) (hdL : d ≤ L) : ∃ N : ℕ, (N:ℝ) ≤ B*F p w d ∧
      Fits p (K:=K) w d₀ N ∧ FitsY p (K:=K) w e₀ N := by
    obtain ⟨N,hN,hX,hY⟩ := hnear n hn w hw hw1
    have hF := F_one_at_bounded p hp w hw d L hd hdL
    have hF0 : 0 ≤ F p w d := (Nat.cast_nonneg n).trans (F_nonneg p w hw d (by linarith))
    refine ⟨N,hN.trans (?_),hX,hY⟩
    exact (mul_le_mul_of_nonneg_left hF hB₁.le).trans (by dsimp [B,f]; nlinarith [mul_nonneg (mul_nonneg hB₂.le hf.le) hF0])
  constructor
  · intro d hd
    rcases le_total L d with hh|hh
    · obtain ⟨N,hN,hX,hY⟩ := hBig d hh
      exact ⟨N,hN,hX⟩
    · obtain ⟨N,hN,hX,hY⟩ := hSmall d (hd₀1.trans hd) hh
      exact ⟨N,hN,fits_increase p w hd hX⟩
  · intro e he
    rcases le_total L e with hh|hh
    · obtain ⟨N,hN,hX,hY⟩ := hBig e hh
      exact ⟨N,hN,hY⟩
    · obtain ⟨N,hN,hX,hY⟩ := hSmall e (he₀.le.trans he) hh
      exact ⟨N,hN,fitsY_increase p w he hY⟩

#print axioms theoremA_upper_uniform
end
end RosWeighted
