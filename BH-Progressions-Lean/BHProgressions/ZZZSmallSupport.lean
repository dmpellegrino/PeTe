import BHProgressions.ZZZMainTorus

/-! The support sizes zero, one, and two. Two distinct frequencies
permit an arbitrary relative phase, so their supremum is exactly the
sum of the two coefficient moduli, strictly larger than the BH norm
if both coefficients are nonzero and the exponent exceeds one. -/
open scoped BigOperators
open Metric
namespace BHProgressions.SmallSupport

open ConcentrationTorus CoefficientNorm

/-- Scalar strict superadditivity of the real power of exponent > 1. -/
theorem strict_add_rpow (x y p : ℝ) (hx : 0 < x) (hy : 0 < y) (hp : 1 < p) :
    x ^ p + y ^ p < (x+y) ^ p := by
  have hx' : x ^ (p-1) < (x+y) ^ (p-1) :=
    Real.rpow_lt_rpow hx.le (by linarith) (by linarith)
  have hy' : y ^ (p-1) < (x+y) ^ (p-1) :=
    Real.rpow_lt_rpow hy.le (by linarith) (by linarith)
  have hr : p-1+1 = p := by ring
  have hsplit (z : ℝ) (hz : 0 < z) : z ^ p = z ^ (p-1)*z := by
    calc
      z ^ p = z ^ (p-1+1) := by rw [hr]
      _ = _ := by rw [Real.rpow_add hz, Real.rpow_one]
  calc
    x ^ p + y ^ p = x ^ (p-1)*x + y ^ (p-1)*y :=
      congrArg₂ (· + ·) (hsplit x hx) (hsplit y hy)
    _ < (x+y) ^ (p-1)*x + (x+y) ^ (p-1)*y :=
      add_lt_add (mul_lt_mul_of_pos_right hx' hx) (mul_lt_mul_of_pos_right hy' hy)
    _ = (x+y) ^ p := by
      rw [← mul_add]
      exact (hsplit (x+y) (add_pos hx hy)).symm

/-- The polynomial BH exponent is strictly above one in degree ≥ 2. -/
theorem q_gt_one (m : ℕ) (hm : 2 ≤ m) : 1 < CoefficientNorm.q m := by
  have hmr : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  unfold CoefficientNorm.q s
  have hd : 0 < (m:ℝ)+1 := by positivity
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ hd).2 (by linarith)

/-- Normalize a nonzero coefficient to its unit phase. -/
noncomputable def phase (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w/(‖w‖:ℂ), by
    apply mem_sphere_zero_iff_norm.2
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]
    exact div_self (ne_of_gt (norm_pos_iff.mpr hw))⟩

theorem phase_times_norm (w : ℂ) (hw : w ≠ 0) :
    (phase w hw : ℂ) * (‖w‖:ℂ) = w := by
  change (w/(‖w‖:ℂ)) * (‖w‖:ℂ) = w
  have hn : (‖w‖:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (norm_pos_iff.mpr hw))
  exact div_mul_cancel₀ _ hn

/-- Every two nonzero coefficients on distinct frequencies can be
simultaneously aligned by choosing a relative torus phase. -/
theorem two_terms_attained {d : ℕ} (a b : Exponent d) (hab : a ≠ b)
    (c : Exponent d → ℂ) (ha : c a ≠ 0) (hb : c b ≠ 0) :
    ∃ z : Fin d → Circle,
      ‖TorusNorm.evaluate {a,b} c TorusNorm.torusChi z‖ = ‖c a‖+‖c b‖ := by
  classical
  let u := phase (c a) ha
  let v := phase (c b) hb
  obtain ⟨z, hz⟩ := Witness.torusChar_surjective (b-a) (sub_ne_zero.mpr (Ne.symm hab)) (u*v⁻¹)
  have hchar : Witness.torusChar b z = Witness.torusChar a z * (u*v⁻¹) := by
    calc
      Witness.torusChar b z = Witness.torusChar (a+(b-a)) z := by
        congr 1
        abel
      _ = Witness.torusChar a z * (u*v⁻¹) := by rw [Witness.torusChar_add, hz]
  have hca : (u:ℂ)*(‖c a‖:ℂ) = c a := phase_times_norm (c a) ha
  have hcb : (v:ℂ)*(‖c b‖:ℂ) = c b := phase_times_norm (c b) hb
  have hv : (v:ℂ) ≠ 0 := Circle.coe_ne_zero v
  refine ⟨z, ?_⟩
  unfold TorusNorm.evaluate TorusNorm.torusChi
  have hmem : a ∉ ({b} : Finset (Exponent d)) := by simpa using hab
  rw [Finset.sum_insert hmem, Finset.sum_singleton, hchar]
  simp only [Circle.coe_mul, Circle.coe_inv]
  have hfactor :
      c a * (Witness.torusChar a z : ℂ) +
        c b * ((Witness.torusChar a z : ℂ) * ((u:ℂ)*(v:ℂ)⁻¹)) =
      (Witness.torusChar a z : ℂ)*(u:ℂ)*((‖c a‖:ℂ)+(‖c b‖:ℂ)) := by
    calc
      _ = ((u:ℂ)*(‖c a‖:ℂ)) * (Witness.torusChar a z : ℂ) +
          ((v:ℂ)*(‖c b‖:ℂ)) * ((Witness.torusChar a z : ℂ) * ((u:ℂ)*(v:ℂ)⁻¹)) := by
        rw [hca, hcb]
      _ = _ := by field_simp [hv]; ring
  rw [hfactor]
  simp only [norm_mul, Circle.norm_coe, one_mul]
  rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Supremum of a two-term polynomial on the torus. -/
theorem two_terms_supNorm {d : ℕ} (a b : Exponent d) (hab : a ≠ b)
    (c : Exponent d → ℂ) (ha : c a ≠ 0) (hb : c b ≠ 0) :
    ConcentrationTorus.q ({a,b} : Finset (Exponent d)) c = ‖c a‖+‖c b‖ := by
  classical
  apply le_antisymm
  · have h := TorusNorm.supNorm_le_l1 ({a,b} : Finset (Exponent d)) c
      TorusNorm.torusChi TorusNorm.torusChi_unit
    simpa [ConcentrationTorus.q, hab] using h
  · obtain ⟨z, hz⟩ := two_terms_attained a b hab c ha hb
    rw [← hz]
    exact TorusNorm.eval_norm_le_sup {a,b} c TorusNorm.torusChi TorusNorm.torusChi_unit z

/-- Strict contractivity for the actual support of two distinct terms. -/
theorem two_terms_strict {d m : ℕ} (a b : Exponent d) (hab : a ≠ b)
    (c : Exponent d → ℂ) (ha : c a ≠ 0) (hb : c b ≠ 0) (hm : 2 ≤ m) :
    coefficientSq m {a,b} c < (ConcentrationTorus.q {a,b} c)^2 := by
  classical
  have hp := q_gt_one m hm
  have hp0 : 0 < CoefficientNorm.q m := by linarith
  have hxy := strict_add_rpow ‖c a‖ ‖c b‖ (CoefficientNorm.q m)
    (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb) hp
  have hmem : a ∉ ({b} : Finset (Exponent d)) := by simpa using hab
  rw [coefficientSq_eq_q m (by omega), Finset.sum_insert hmem,
    Finset.sum_singleton, two_terms_supNorm a b hab c ha hb]
  calc
    _ < ((‖c a‖+‖c b‖) ^ CoefficientNorm.q m) ^ (2 / CoefficientNorm.q m) :=
      Real.rpow_lt_rpow (by positivity) hxy (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        show CoefficientNorm.q m * (2/CoefficientNorm.q m) = 2 by
          field_simp [ne_of_gt hp0], Real.rpow_two]

/-- Exact supremum for a singleton support. -/
theorem singleton_supNorm {d : ℕ} (a : Exponent d) (c : Exponent d → ℂ) :
    ConcentrationTorus.q {a} c = ‖c a‖ := by
  classical
  apply le_antisymm
  · simpa [ConcentrationTorus.q] using
      (TorusNorm.supNorm_le_l1 {a} c TorusNorm.torusChi TorusNorm.torusChi_unit)
  · have h := TorusNorm.eval_norm_le_sup {a} c TorusNorm.torusChi TorusNorm.torusChi_unit
      (fun _ => (1:Circle))
    simpa [TorusNorm.evaluate, TorusNorm.torusChi_unit, norm_mul, ConcentrationTorus.q] using h

/-- Equality for a monomial in every positive degree. -/
theorem singleton_eq {d m : ℕ} (a : Exponent d) (c : Exponent d → ℂ) (hm : 0 < m) :
    coefficientSq m {a} c = (ConcentrationTorus.q {a} c)^2 := by
  classical
  rw [singleton_supNorm, coefficientSq, powerMass, Finset.sum_singleton,
    ← Real.rpow_mul (sq_nonneg ‖c a‖), s_cancel m hm, Real.rpow_one]

/-- The zero polynomial has equal norms. -/
theorem empty_eq {d m : ℕ} (c : Exponent d → ℂ) (hm : 0 < m) :
    coefficientSq m ∅ c = (ConcentrationTorus.q ∅ c)^2 := by
  have hs : 0 < (1/s m : ℝ) := one_div_pos.mpr (s_pos m hm)
  have hq : ConcentrationTorus.q ∅ c = 0 := by
    apply le_antisymm
    · simpa [ConcentrationTorus.q] using
        (TorusNorm.supNorm_le_l1 (∅ : Finset (Exponent d)) c
          TorusNorm.torusChi TorusNorm.torusChi_unit)
    · exact TorusNorm.supNorm_nonneg ∅ c TorusNorm.torusChi TorusNorm.torusChi_unit
  rw [coefficientSq, powerMass, Finset.sum_empty, Real.zero_rpow (ne_of_gt hs), hq, zero_pow (by decide : (2:ℕ) ≠ 0)]

/-- Pair cardinality form, as needed for the global theorem. -/
theorem card_two_strict {d m : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hcard : S.card = 2) (hnz : ∀ j ∈ S, c j ≠ 0) (hm : 2 ≤ m) :
    coefficientSq m S c < (ConcentrationTorus.q S c)^2 := by
  classical
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hcard
  subst S
  exact two_terms_strict a b hab c (hnz a (by simp)) (hnz b (by simp)) hm

/-- Cardinality-one form of equality. -/
theorem card_one_eq {d m : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hcard : S.card = 1) (hm : 0 < m) :
    coefficientSq m S c = (ConcentrationTorus.q S c)^2 := by
  obtain ⟨a, hS⟩ := Finset.card_eq_one.mp hcard
  subst S
  exact singleton_eq a c hm

end BHProgressions.SmallSupport

#print axioms BHProgressions.SmallSupport.strict_add_rpow
#print axioms BHProgressions.SmallSupport.q_gt_one
#print axioms BHProgressions.SmallSupport.phase_times_norm
#print axioms BHProgressions.SmallSupport.two_terms_attained
#print axioms BHProgressions.SmallSupport.two_terms_supNorm
#print axioms BHProgressions.SmallSupport.two_terms_strict
#print axioms BHProgressions.SmallSupport.singleton_supNorm
#print axioms BHProgressions.SmallSupport.singleton_eq
#print axioms BHProgressions.SmallSupport.empty_eq
#print axioms BHProgressions.SmallSupport.card_two_strict
#print axioms BHProgressions.SmallSupport.card_one_eq
