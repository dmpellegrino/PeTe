import FirstGridC
namespace TypicalBH
open Real MeasureTheory Radial
noncomputable section
variable {d : ℕ}
def meshFactor (m d : ℕ) : ℝ :=
  √(((d:ℝ)+1-1)*m*(m+((d:ℝ)+1))/(((d:ℝ)+1)*((d:ℝ)+1+1)))
theorem nearVariance (m : ℕ) (θ φ : BoxC d) {r : ℝ}
    (h : ∀ i, |(θ i).val - (φ i).val| ≤ r) :
    (∫ a : Coeff (full m (d+1)), ‖boxField θ a - boxField φ a‖^2
      ∂gaussian (Coeff (full m (d+1)))) ≤ (meshFactor m d * r)^2 := by
  refine (boxIncrement m θ φ).trans ?_
  have hs : (∑ j, ((θ j).val - (φ j).val)^2) ≤ (d:ℝ)*r^2 := by
    calc
      _ ≤ ∑ _j : Fin d, r^2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤
    (m:ℝ)*(m+↑(d+1:ℕ))/(↑(d+1:ℕ)*(↑(d+1:ℕ)+1):ℝ))).trans_eq ?_
  unfold meshFactor
  push_cast
  rw [add_sub_cancel_right, mul_pow, sq_sqrt (by positivity)]
  ring

theorem geometricUnion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (E : ℕ → Set Ω) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, μ.real (E k) ≤ c*(1/2:ℝ)^k) :
    μ.real (⋃ k, E k) ≤ 2*c := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left c
  have ht : μ (⋃ k, E k) ≤ ENNReal.ofReal (2*c) := by
    refine (measure_iUnion_le E).trans ?_
    rw [show 2*c = ∑' k : ℕ, c*(1/2:ℝ)^k by rw [hs.tsum_eq]; ring,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
    exact ENNReal.tsum_le_tsum fun k => by
      simpa [Measure.real] using ENNReal.ofReal_le_ofReal (h k)
  simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*c)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top ht

theorem finiteUnionC {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (S : Finset ι) (E : ι → Set Ω) {c : ℝ} (h : ∀ i ∈ S, μ.real (E i) ≤ c) :
    μ.real {a | ∃ i ∈ S, a ∈ E i} ≤ S.card * c := by
  rw [show {a | ∃ i ∈ S, a ∈ E i} = ⋃ i ∈ S, E i by ext; simp]
  exact (measureReal_biUnion_finset_le S E).trans
    ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))
#print axioms nearVariance
#print axioms geometricUnion
#print axioms finiteUnionC
end
end TypicalBH

