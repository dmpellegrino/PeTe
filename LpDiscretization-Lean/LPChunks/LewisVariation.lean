import LPChunks.LewisReduction

namespace PTLewis

open scoped RealInnerProductSpace

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The determinant correction for a rank-one change of the quadratic
form in direction y is (1+t‖y‖²)^(-p/(2r)). -/
noncomputable def lewisVariation (a : I → E) (p r : ℝ) (y : E) (t : ℝ) :=
  (1 + t * ‖y‖^2) ^ (-(p/2)/r) *
    ∑ i, (‖a i‖^2 + t * ⟪a i,y⟫^2) ^ (p/2)

/-- Directional stationarity, including zero rows. -/
theorem lewis_variation_isotropy (a : I → E) (p r : ℝ) (hp : 2 < p) (y : E)
    (hmin : IsLocalMin (lewisVariation a p r y) 0) :
    ∑ i, ‖a i‖ ^ (p-2) * ⟪a i,y⟫^2 = (∑ i, ‖a i‖ ^ p) / r * ‖y‖^2 := by
  have hlin (A B : ℝ) : HasDerivAt (fun t : ℝ => A + t*B) B 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A)
  have hdet : HasDerivAt (fun t : ℝ => (1+t*‖y‖^2)^(-(p/2)/r))
      (‖y‖^2 * (-(p/2)/r)) 0 := by
    simpa using (hlin 1 (‖y‖^2)).rpow_const (p := -(p/2)/r) (Or.inl (by simp))
  have hp2 : 1 ≤ p/2 := by linarith
  have hpow (x : ℝ) (hx : 0 ≤ x) (q : ℝ) :
      (x^2)^q = x^(2*q) := by
    rw [← Real.rpow_natCast_mul hx]
    norm_num
  have hterm (i : I) : HasDerivAt
      (fun t : ℝ => (‖a i‖^2 + t*⟪a i,y⟫^2)^(p/2))
      ((p/2)*(‖a i‖^(p-2)*⟪a i,y⟫^2)) 0 := by
    have h := (hlin (‖a i‖^2) (⟪a i,y⟫^2)).rpow_const (Or.inr hp2)
    rw [zero_mul,add_zero,hpow _ (norm_nonneg _),show 2*(p/2-1) = p-2 by ring] at h
    convert h using 1
    ring
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ => hterm i)
  have hz := hmin.hasDerivAt_eq_zero (hdet.mul hsum)
  simp only [zero_mul,add_zero,one_pow,zero_add,Real.one_rpow,one_mul,
    hpow _ (norm_nonneg _), show 2*(p/2) = p by ring, ← Finset.mul_sum] at hz
  apply mul_left_cancel₀ (show p/2 ≠ 0 by linarith)
  simp only [div_eq_mul_inv] at hz ⊢
  linarith only [hz]

#print axioms lewis_variation_isotropy


/-- Hölder gives the ball inclusion at the Lewis level, without
dividing by the length of a row. -/
theorem lewis_sublevel_norm (a : I → E) (p r : ℝ) (hp : 2 < p) (hr : 0 < r)
    (y : E) (hmin : IsLocalMin (lewisVariation a p r y) 0)
    (hB : 0 < ∑ i, ‖a i‖^p)
    (hy : (∑ i, |⟪a i,y⟫|^p) ≤ (∑ i, ‖a i‖^p) / r^(p/2)) :
    ‖y‖ ≤ 1 := by
  let B := ∑ i, ‖a i‖^p
  have hp0 : 0 < p := by linarith
  have hq : 1 < p/2 := by linarith
  have hc : Real.HolderConjugate (p/2) (p/(p-2)) := by
    apply (Real.holderConjugate_iff_eq_conjExponent hq).2
    change p/(p-2) = (p/2)/(p/2-1)
    field_simp [show p-2 ≠ 0 by linarith,show p/2-1 ≠ 0 by linarith]
  have hg := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun i => |⟪a i,y⟫|^2) (g := fun i => ‖a i‖^(p-2)) hc
    (fun i _ => sq_nonneg _) (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have he (x : ℝ) : (|x|^2)^(p/2) = |x|^p := by
    rw [← Real.rpow_natCast_mul (abs_nonneg _)]
    norm_num
    rw [show 2*(p/2) = p by ring]
  have hf (x : ℝ) (hx : 0 ≤ x) : (x^(p-2))^(p/(p-2)) = x^p := by
    rw [← Real.rpow_mul hx,mul_div_cancel₀ _ (by linarith : p-2 ≠ 0)]
  simp_rw [he,hf _ (norm_nonneg _),sq_abs] at hg
  have hh : B/r * ‖y‖^2 ≤ B/r := by
    calc
      _ = ∑ i, ‖a i‖^(p-2)*⟪a i,y⟫^2 := (lewis_variation_isotropy a p r hp y hmin).symm
      _ = ∑ i, ⟪a i,y⟫^2*‖a i‖^(p-2) := by simp_rw [mul_comm (‖_‖ ^ (p-2))]
      _ ≤ _ := hg
      _ ≤ (B/r^(p/2))^(1/(p/2)) * B^(1/(p/(p-2))) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
            hy (by positivity)) (Real.rpow_nonneg hB.le _)
      _ = B/r := by
        have hb : 0 < B := hB
        rw [Real.div_rpow hb.le (by positivity),← Real.rpow_mul hr.le,
          mul_one_div,div_self (by positivity : p/2 ≠ 0),Real.rpow_one,
          div_mul_eq_mul_div,← Real.rpow_add hb]
        have hsum : 1/(p/2) + 1/(p/(p-2)) = 1 := by
          field_simp [hp0.ne',show p-2 ≠ 0 by linarith]
        rw [hsum,Real.rpow_one]
  have ht := (mul_le_iff_le_one_right (div_pos hB hr)).mp hh
  nlinarith [norm_nonneg y]

#print axioms lewis_sublevel_norm
end PTLewis

