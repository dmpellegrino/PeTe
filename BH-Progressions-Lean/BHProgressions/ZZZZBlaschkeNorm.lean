import BHProgressions.ZZZBlaschkeContract
import BHProgressions.ZZCoefficientNorm

/-! The genuine band support, equal-modulus competitors, and the exact
coefficient power-sum lower estimate on the good total-degree layer of
the manuscript. The probabilistic estimate for mass is proved separately. -/

noncomputable section

open scoped BigOperators Topology

namespace BHProgressions.Blaschke

local instance (ι : Type*) : DecidableEq ι := Classical.decEq ι

variable {ι : Type*} [Fintype ι]

def bandSupport (ι : Type*) [Fintype ι] (h d : ℕ) : Finset (ι → ℕ) :=
  (taylorBox ι (d+h+1)).filter (fun α => bandCoeff h d α ≠ 0)

theorem mem_bandSupport {h d : ℕ} {α : ι → ℕ} :
    α ∈ bandSupport ι h d ↔ bandCoeff h d α ≠ 0 := by
  unfold bandSupport
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro ha
    refine ⟨?_, ha⟩
    by_contra hn
    exact ha (bandCoeff_zero_outside_box h d α hn)

/-- Frequencies below the band have zero coefficient. -/
theorem bandCoeff_zero_of_degree_lt (h d : ℕ) (α : ι → ℕ)
    (ha : totalDegree α+h < d) : bandCoeff h d α = 0 := by
  have hh : ((h : ℝ)+1) ≤ |((((totalDegree α : ℕ) : ℤ)-(d : ℤ)) : ℝ)| := by
    push_cast
    have hnat : totalDegree α+h+1 ≤ d := by omega
    have hR : (totalDegree α : ℝ)+(h : ℝ)+1 ≤ (d : ℝ) := by exact_mod_cast hnat
    rw [abs_of_nonpos (by linarith)]
    linarith
  unfold bandCoeff
  change fejerWeight h (((totalDegree α : ℕ) : ℤ)-(d : ℤ))*productCoeff α = 0
  rw [fejerWeight_zero_of_abs_ge h _ (by simpa only [Int.cast_sub] using hh), zero_mul]

theorem mem_bandSupport_degree {h d : ℕ} {α : ι → ℕ}
    (ha : α ∈ bandSupport ι h d) :
    d ≤ totalDegree α+h ∧ totalDegree α ≤ d+h := by
  have hp := mem_bandSupport.mp ha
  constructor
  · by_contra! hn
    exact hp (bandCoeff_zero_of_degree_lt h d α hn)
  · by_contra! hn
    exact hp (bandCoeff_zero_of_degree_gt h d α hn)

/-- Every nonzero band coefficient has a distinct nonzero competitor
of the same modulus when d≥2 and h<d. -/
theorem bandSupport_equal_competitor (d h : ℕ) (hd : 2 ≤ d) (hh : h < d)
    (α : Fin d → ℕ) (ha : α ∈ bandSupport (Fin d) h d) :
    ∃ β ∈ bandSupport (Fin d) h d, β ≠ α ∧
      ‖(bandCoeff h d β : ℂ)‖ = ‖(bandCoeff h d α : ℂ)‖ := by
  have hdegree := (mem_bandSupport_degree ha).1
  have hr : 0 < totalDegree α := by omega
  obtain ⟨β, hb, _, hs⟩ :=
    bandCoeff_layer_competitor d (totalDegree α) h hd hr α rfl
  have hb0 : bandCoeff h d β ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    exact (mem_bandSupport.mp ha) (sq_eq_zero_iff.mp hs.symm)
  refine ⟨β, mem_bandSupport.mpr hb0, hb, ?_⟩
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have habs : |bandCoeff h d β|^2 = |bandCoeff h d α|^2 := by simpa only [sq_abs] using hs
  have hn₁ := abs_nonneg (bandCoeff h d β)
  have hn₂ := abs_nonneg (bandCoeff h d α)
  have hf : (|bandCoeff h d β|-|bandCoeff h d α|) *
      (|bandCoeff h d β|+|bandCoeff h d α|) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with he | he <;> linarith

/-- Exact good-layer set from the manuscript. -/
def goodBox (d h : ℕ) (R : ℝ) : Finset (Fin d → ℕ) :=
  (taylorBox (Fin d) (d+h+1)).filter
    (fun α => |(totalDegree α : ℝ)-(d : ℝ)| ≤ R)

theorem productCoeff_ne_zero (α : ι → ℕ) : productCoeff α ≠ 0 := by
  intro h
  have hp := productCoeff_sq α
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hp
  have hh : 0 < (1/2 : ℝ)^(Fintype.card ι + ∑ i, α i) := by positivity
  linarith

theorem goodBox_subset_bandSupport (d h : ℕ) (R : ℝ)
    (hRh : R ≤ (h : ℝ)) :
    goodBox d h R ⊆ bandSupport (Fin d) h d := by
  intro α ha
  have hg := (Finset.mem_filter.mp ha).2
  have hw : 0 < fejerWeight h (((totalDegree α : ℕ) : ℤ)-(d : ℤ)) := by
    apply fejerWeight_pos_of_abs_le
    push_cast
    exact hg.trans hRh
  apply mem_bandSupport.mpr
  exact mul_ne_zero hw.ne' (productCoeff_ne_zero α)

/-- A good-layer coefficient has Fejér multiplier at least 1-R/(h+1). -/
theorem fejerWeight_lower_good (d h : ℕ) (R : ℝ) (α : Fin d → ℕ)
    (ha : |(totalDegree α : ℝ)-(d : ℝ)| ≤ R) :
    1-R/((h : ℝ)+1) ≤ fejerWeight h (((totalDegree α : ℕ):ℤ)-(d : ℤ)) := by
  unfold fejerWeight
  apply le_trans _ (le_max_left _ _)
  push_cast
  have hb := div_le_div_of_nonneg_right ha (show 0 ≤ (h : ℝ)+1 by positivity)
  linarith

/-- Exact power identity for the geometric coefficient law. -/
theorem productCoeff_power_s (m d : ℕ) (α : Fin d → ℕ) :
    ((productCoeff α)^2)^(CoefficientNorm.s m) =
      (productCoeff α)^2 * (2 : ℝ)^(((d : ℝ)+(totalDegree α : ℝ))/((m : ℝ)+1)) := by
  rw [productCoeff_sq_rpow]
  simp only [Fintype.card_fin, Nat.cast_add]
  change ((2 : ℝ)^(-((d : ℝ)+(totalDegree α : ℝ))))^(CoefficientNorm.s m) =
    (2 : ℝ)^(-((d : ℝ)+(totalDegree α : ℝ))) *
      (2 : ℝ)^(((d : ℝ)+(totalDegree α : ℝ))/((m : ℝ)+1))
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  unfold CoefficientNorm.s
  have hm : (m : ℝ)+1 ≠ 0 := by positivity
  field_simp [hm]; ring

/-- Rewriting the q-th power as the s-th power of the squared coefficient. -/
theorem norm_rpow_q_eq (m : ℕ) (x : ℝ) :
    ‖(x : ℂ)‖^(CoefficientNorm.q m) = (x^2)^(CoefficientNorm.s m) := by
  rw [Complex.norm_real, Real.norm_eq_abs, ← sq_abs x,
    ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
  simp [CoefficientNorm.q]

/-- The actual pointwise good-layer estimate: each q-th power is bounded
below by its geometric probability times a uniform factor. -/
theorem good_coefficient_q_lower (m d h : ℕ) (hm : 0 < m)
    (R : ℝ) (_hR : 0 ≤ R) (hRh : R ≤ (h : ℝ)) (α : Fin d → ℕ)
    (ha : |(totalDegree α : ℝ)-(d : ℝ)| ≤ R) :
    (productCoeff α)^2 * (1-R/((h : ℝ)+1))^(CoefficientNorm.q m) *
      (2 : ℝ)^((2*(d : ℝ)-R)/((m : ℝ)+1)) ≤
      ‖(bandCoeff h d α : ℂ)‖^(CoefficientNorm.q m) := by
  let w := fejerWeight h (((totalDegree α : ℕ):ℤ)-(d : ℤ))
  let u := 1-R/((h : ℝ)+1)
  have hw : 0 ≤ w := fejerWeight_nonneg _ _
  have hu : 0 ≤ u := by
    have hden : 0 < (h : ℝ)+1 := by positivity
    have hd : R/((h : ℝ)+1) ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    dsimp [u]
    linarith
  have hwu : u ≤ w := fejerWeight_lower_good d h R α ha
  have hq : 0 ≤ CoefficientNorm.q m := by
    unfold CoefficientNorm.q
    linarith [CoefficientNorm.s_pos m hm]
  have hwq := Real.rpow_le_rpow hu hwu hq
  have hS : 2*(d : ℝ)-R ≤ (d : ℝ)+(totalDegree α : ℝ) := by
    have hneg := (abs_le.mp ha).1
    linarith
  have hExp : (2*(d : ℝ)-R)/((m : ℝ)+1) ≤
      ((d : ℝ)+(totalDegree α : ℝ))/((m : ℝ)+1) :=
    div_le_div_of_nonneg_right hS (by positivity)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hExp
  have hband : bandCoeff h d α = w*productCoeff α := rfl
  rw [norm_rpow_q_eq, hband, mul_pow,
    Real.mul_rpow (sq_nonneg w) (sq_nonneg (productCoeff α)),
    ← norm_rpow_q_eq m w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
    productCoeff_power_s m d α]
  change (productCoeff α)^2*u^(CoefficientNorm.q m)*
      (2 : ℝ)^((2*(d : ℝ)-R)/((m : ℝ)+1)) ≤ _
  calc
    _ ≤ (productCoeff α)^2*w^(CoefficientNorm.q m)*
          (2 : ℝ)^((2*(d : ℝ)-R)/((m : ℝ)+1)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwq (sq_nonneg _)) (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (productCoeff α)^2*w^(CoefficientNorm.q m)*
          (2 : ℝ)^(((d : ℝ)+(totalDegree α : ℝ))/((m : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hw _))
    _ = _ := by ring

/-- Summation of the pointwise inequality over the good coefficients,
followed by inclusion in the genuine nonzero support. A lower mass bound
L from the separate Chebyshev module supplies the desired quantitative
coefficient lower bound. -/
theorem band_q_sum_lower (m d h : ℕ) (hm : 0 < m) (R : ℝ)
    (hR : 0 ≤ R) (hRh : R ≤ (h : ℝ)) (L : ℝ)
    (hMass : L ≤ ∑ α ∈ goodBox d h R, (productCoeff α)^2) :
    L * (1-R/((h : ℝ)+1))^(CoefficientNorm.q m) *
      (2 : ℝ)^((2*(d : ℝ)-R)/((m : ℝ)+1)) ≤
      ∑ α ∈ bandSupport (Fin d) h d, ‖(bandCoeff h d α : ℂ)‖^(CoefficientNorm.q m) := by
  have hu : 0 ≤ 1-R/((h : ℝ)+1) := by
    have hden : 0 < (h : ℝ)+1 := by positivity
    have hd : R/((h : ℝ)+1) ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    linarith
  let u := (1-R/((h : ℝ)+1))^(CoefficientNorm.q m)
  let v := (2 : ℝ)^((2*(d : ℝ)-R)/((m : ℝ)+1))
  have hu' : 0 ≤ u := Real.rpow_nonneg hu _
  have hv : 0 ≤ v := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ (∑ α ∈ goodBox d h R, (productCoeff α)^2)*u*v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMass hu') hv
    _ = ∑ α ∈ goodBox d h R, (productCoeff α)^2*u*v := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ ∑ α ∈ goodBox d h R, ‖(bandCoeff h d α : ℂ)‖^(CoefficientNorm.q m) := by
      apply Finset.sum_le_sum
      intro α ha
      exact good_coefficient_q_lower m d h hm R hR hRh α (Finset.mem_filter.mp ha).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (goodBox_subset_bandSupport d h R hRh)
      (fun α _ _ => Real.rpow_nonneg (norm_nonneg _) _)

end BHProgressions.Blaschke

#print axioms BHProgressions.Blaschke.mem_bandSupport
#print axioms BHProgressions.Blaschke.bandCoeff_zero_of_degree_lt
#print axioms BHProgressions.Blaschke.mem_bandSupport_degree
#print axioms BHProgressions.Blaschke.bandSupport_equal_competitor
#print axioms BHProgressions.Blaschke.productCoeff_ne_zero
#print axioms BHProgressions.Blaschke.goodBox_subset_bandSupport
#print axioms BHProgressions.Blaschke.fejerWeight_lower_good
#print axioms BHProgressions.Blaschke.productCoeff_power_s
#print axioms BHProgressions.Blaschke.norm_rpow_q_eq
#print axioms BHProgressions.Blaschke.good_coefficient_q_lower
#print axioms BHProgressions.Blaschke.band_q_sum_lower

end
