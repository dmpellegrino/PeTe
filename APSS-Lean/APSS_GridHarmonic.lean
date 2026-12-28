import APSS_GridSummation
import APSS_GridHolderMeans
open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

theorem gridPowerStep_le (r : ℕ) {b : ℝ} (hb : b ≤ 1) :
    ((r:ℝ)+1)^b-(r:ℝ)^b ≤ ((r:ℝ)+1)^(b-1) := by
  have hpos : 0 < (r:ℝ)+1 := by positivity
  have hn : 0 ≤ (r:ℝ) := by positivity
  have hratio : 0 ≤ (r:ℝ)/((r:ℝ)+1) := by positivity
  have hrat1 : (r:ℝ)/((r:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ hpos]; linarith
  have h := Real.self_le_rpow_of_le_one hratio hrat1 hb
  rw [Real.div_rpow hn hpos.le] at h
  have hp : 0 < ((r:ℝ)+1)^b := Real.rpow_pos_of_pos hpos b
  have hh := (le_div_iff₀ hp).mp h
  rw [Real.rpow_sub_one hpos.ne']
  linarith [show (r:ℝ)/((r:ℝ)+1)*((r:ℝ)+1)^b =
      ((r:ℝ)+1)^b - ((r:ℝ)+1)^b/((r:ℝ)+1) by field_simp; ring]

def gridHarmonic (d : ℕ) : ℝ := ∑ r ∈ Finset.range d, (((r:ℝ)+1)⁻¹)

theorem gridHarmonic_nonneg (d : ℕ) : 0 ≤ gridHarmonic d := by
  unfold gridHarmonic
  positivity

theorem gridHarmonic_mono {d D : ℕ} (h : d ≤ D) : gridHarmonic d ≤ gridHarmonic D := by
  unfold gridHarmonic
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun r _ _ => by positivity)

theorem gridHarmonic_le_log (d : ℕ) : gridHarmonic d ≤ 1 + Real.log (d:ℝ) := by
  induction d with
  | zero => simp [gridHarmonic]
  | succ d ih =>
    by_cases h0 : d = 0
    · subst d
      norm_num [gridHarmonic]
    · have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hd1 : 0 < (d:ℝ)+1 := by positivity
      have H := Real.log_le_sub_one_of_pos (div_pos hd hd1)
      rw [Real.log_div hd.ne' hd1.ne'] at H
      have hstep : ((d:ℝ)+1)⁻¹ ≤ Real.log ((d:ℝ)+1)-Real.log (d:ℝ) := by
        have E : (d:ℝ)/((d:ℝ)+1)-1 = -((d:ℝ)+1)⁻¹ := by field_simp; ring
        linarith
      unfold gridHarmonic at *
      rw [Finset.sum_range_succ]
      push_cast
      linarith

theorem gridWeightedDelta_le_harmonic {d : ℕ} (w : Fin d → ℝ) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hw : ∑ i, |w i|^(1/b) ≤ 1) :
    (∑ r ∈ Finset.range d, ((r:ℝ)+1)^b * gridDelta w r) ≤ gridHarmonic d ^ (1-b) := by
  have hb1' : 0 < 1-b := by linarith
  have Hc : (1/b : ℝ).HolderConjugate (1/(1-b)) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(lt_div_iff₀ hb0).mpr (by linarith), ?_⟩
    simp
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg
    (s := Finset.range d) (f := gridMagnitude w) (g := fun r => ((r:ℝ)+1)^(b-1))
    Hc (fun r _ => gridMagnitude_nonneg w r) (fun r _ => by positivity)
  have E₁ : 1/(1/b) = b := by simp
  have E₂ : 1/(1/(1-b)) = 1-b := by simp
  have E₃ (r : ℕ) : (((r:ℝ)+1)^(b-1))^(1/(1-b)) = (((r:ℝ)+1)⁻¹) := by
    rw [← Real.rpow_mul (by positivity : 0 ≤ (r:ℝ)+1)]
    have E : (b-1)*(1/(1-b)) = -1 := by field_simp; ring
    rw [E,Real.rpow_neg_one]
  rw [E₁,E₂,← Fin.sum_univ_eq_sum_range (fun r => gridMagnitude w r ^ (1/b)),gridMagnitude_power_sum] at H
  simp_rw [E₃] at H
  change _ ≤ (∑ i, |w i|^(1/b))^b * gridHarmonic d^(1-b) at H
  have H' : (∑ i, |w i|^(1/b))^b ≤ 1 := by
    simpa using Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, |w i|^(1/b)) hw hb0.le
  calc
    _ = ∑ r ∈ Finset.range d, (((r:ℝ)+1)^b - (r:ℝ)^b)* gridMagnitude w r := by
      have E := gridDelta_weighted_sum w (fun r => (r:ℝ)^b)
      simpa [Real.zero_rpow hb0.ne'] using E
    _ ≤ ∑ r ∈ Finset.range d, gridMagnitude w r * ((r:ℝ)+1)^(b-1) := by
      apply Finset.sum_le_sum
      intro r _
      rw [mul_comm (gridMagnitude w r)]
      exact mul_le_mul_of_nonneg_right (gridPowerStep_le r hb1.le) (gridMagnitude_nonneg w r)
    _ ≤ _ := H.trans (by
      simpa using mul_le_mul_of_nonneg_right H' (Real.rpow_nonneg (gridHarmonic_nonneg d) _))


theorem gridWeight_le_forward {a c b : ℝ} (ha : 0 < a) (hc : a ≤ c) (hb : b ≤ 1) :
    a ≤ a^b*c^(1-b) := by
  calc
    a = a^b*a^(1-b) := by rw [← Real.rpow_add ha]; ring_nf; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hc (by linarith)) (by positivity)

theorem gridWeight_le_transpose {a c b : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : (1/2:ℝ) ≤ b) :
    Real.sqrt (a*c) ≤ a^b*c^(1-b) := by
  have ha' : 0 < a := hc.trans_le ha
  rw [Real.sqrt_eq_rpow,Real.mul_rpow ha'.le hc.le]
  have E₁ : c ^ (1 / 2 : ℝ) = c ^ (1-b) * c ^ (b-1/2) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  have E₂ : a ^ (1 / 2 : ℝ) * a ^ (b-1/2) = a ^ b := by
    rw [← Real.rpow_add ha']; congr 1; ring
  rw [E₁]
  calc
    _ = a^(1/2 : ℝ)*c^(b-1/2)*c^(1-b) := by ring
    _ ≤ a^(1/2 : ℝ)*a^(b-1/2)*c^(1-b) := by
      gcongr
    _ = _ := by rw [E₂]

theorem gridDoubleWeight_le {m n : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) {b : ℝ}
    (hb : (1/2:ℝ) ≤ b) (hb1 : b ≤ 1) :
    (∑ l ∈ Finset.range m, ∑ k ∈ Finset.range (min (l+1) n), ((k:ℝ)+1)*gridDelta x k*gridDelta y l) +
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (min k m), Real.sqrt (((k:ℝ)+1)*((l:ℝ)+1))*gridDelta x k*gridDelta y l)
    ≤ (∑ k ∈ Finset.range n, ((k:ℝ)+1)^b*gridDelta x k) *
      (∑ l ∈ Finset.range m, ((l:ℝ)+1)^(1-b)*gridDelta y l) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [gridRectangle_split]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro l hl
    apply Finset.sum_le_sum
    intro k hk
    have hkl : k ≤ l := by have H := Finset.mem_range.mp hk; omega
    have h := gridWeight_le_forward (a := (k:ℝ)+1) (c := (l:ℝ)+1) (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hkl) hb1
    calc
      _ ≤ (((k:ℝ)+1)^b*((l:ℝ)+1)^(1-b))*gridDelta x k*gridDelta y l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (gridDelta_nonneg x k)) (gridDelta_nonneg y l)
      _ = _ := by ring
  · apply Finset.sum_le_sum
    intro k hk
    apply Finset.sum_le_sum
    intro l hl
    have hkl : l ≤ k := by have H := Finset.mem_range.mp hl; omega
    have h := gridWeight_le_transpose (a := (k:ℝ)+1) (c := (l:ℝ)+1) (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hkl) hb
    calc
      _ ≤ (((k:ℝ)+1)^b*((l:ℝ)+1)^(1-b))*gridDelta x k*gridDelta y l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (gridDelta_nonneg x k)) (gridDelta_nonneg y l)
      _ = _ := by ring

theorem gridDoubleWeight_le_log {m n : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) {b : ℝ}
    (hb : (1/2:ℝ) ≤ b) (hb1 : b < 1)
    (hx : ∑ i, |x i|^(1/b) ≤ 1) (hy : ∑ i, |y i|^(1/(1-b)) ≤ 1) :
    (∑ l ∈ Finset.range m, ∑ k ∈ Finset.range (min (l+1) n), ((k:ℝ)+1)*gridDelta x k*gridDelta y l) +
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (min k m), Real.sqrt (((k:ℝ)+1)*((l:ℝ)+1))*gridDelta x k*gridDelta y l)
    ≤ 1 + Real.log ((max m n : ℕ):ℝ) := by
  have hb0 : 0 < b := by linarith
  have hb' : 0 < 1-b := by linarith
  have hx' := gridWeightedDelta_le_harmonic x hb0 hb1 hx
  have hy' := gridWeightedDelta_le_harmonic y hb' (by linarith : 1-b < 1) hy
  simp only [sub_sub_cancel] at hy'
  have hnx := Real.rpow_le_rpow (gridHarmonic_nonneg n) (gridHarmonic_mono (le_max_right m n)) hb'.le
  have hmy := Real.rpow_le_rpow (gridHarmonic_nonneg m) (gridHarmonic_mono (le_max_left m n)) hb0.le
  have hsy : 0 ≤ ∑ l ∈ Finset.range m, ((l:ℝ)+1)^(1-b)*gridDelta y l :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (by positivity) (gridDelta_nonneg y l))
  calc
    _ ≤ _ := gridDoubleWeight_le x y hb hb1.le
    _ ≤ gridHarmonic (max m n)^(1-b)*gridHarmonic (max m n)^b :=
      mul_le_mul (hx'.trans hnx) (hy'.trans hmy) hsy (Real.rpow_nonneg (gridHarmonic_nonneg _) _)
    _ = gridHarmonic (max m n) := by
      rw [← Real.rpow_add' (gridHarmonic_nonneg _) (by linarith : 1-b+b ≠ 0)]
      ring_nf
      simp
    _ ≤ _ := gridHarmonic_le_log (max m n)

#print axioms gridPowerStep_le
#print axioms gridHarmonic_nonneg
#print axioms gridHarmonic_mono
#print axioms gridHarmonic_le_log
#print axioms gridWeightedDelta_le_harmonic
#print axioms gridWeight_le_forward
#print axioms gridWeight_le_transpose
#print axioms gridDoubleWeight_le
#print axioms gridDoubleWeight_le_log
end
end APSS
