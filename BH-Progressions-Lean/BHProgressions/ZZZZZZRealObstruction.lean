import BHProgressions.Witness
import BHProgressions.Polynomial

/-! The real-coefficient obstruction in Remark 1.1: a three-point
arithmetic-progression-free support does not imply contractivity on
the real cube. -/

namespace BHProgressions.RealObstruction
open scoped BigOperators

noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] theorem exp2_zero (a b : ℕ) : exp2 a b 0 = a := by
  simp [exp2]

@[simp] theorem exp2_one (a b : ℕ) : exp2 a b 1 = b := by
  simp [exp2]

theorem exp2_degree (a b : ℕ) : (exp2 a b).degree = a+b := by
  rw [PolynomialBridge.degree_eq_sum, Fin.sum_univ_two, exp2_zero, exp2_one]

noncomputable def prescribed (m : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  {exp2 m 0, exp2 (m-1) 1, exp2 0 m}

theorem prescribed_degree (m : ℕ) (hm : 1 ≤ m) :
    ∀ a ∈ prescribed m, a.degree = m := by
  intro a ha
  simp only [prescribed, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl <;> rw [exp2_degree] <;> omega

/-- There is no nontrivial midpoint among the three prescribed exponents. -/
theorem prescribed_no_midpoint (m : ℕ) (hm : 4 ≤ m)
    (a c b : Fin 2 →₀ ℕ) (ha : a ∈ prescribed m) (hc : c ∈ prescribed m)
    (hb : b ∈ prescribed m) (hmid : ∀ i, a i+b i=c i+c i) : b=c := by
  have h0 := hmid 0
  simp only [prescribed, Finset.mem_insert, Finset.mem_singleton] at ha hc hb
  rcases ha with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl <;> simp only [exp2_zero] at h0 <;>
    first | rfl | omega

noncomputable def realP (m : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.monomial (exp2 m 0) 1 + MvPolynomial.monomial (exp2 0 m) (-1)

theorem realP_homogeneous (m : ℕ) : (realP m).IsHomogeneous m := by
  unfold realP
  exact (MvPolynomial.isHomogeneous_monomial (1:ℝ) (by simp [exp2_degree])).add
    (MvPolynomial.isHomogeneous_monomial (-1:ℝ) (by simp [exp2_degree]))

theorem endpoints_distinct (m : ℕ) (hm : 0 < m) : exp2 m 0 ≠ exp2 0 m := by
  intro h
  have hz := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  simp only [exp2_zero] at hz
  omega

theorem coeff_realP (m : ℕ) (a : Fin 2 →₀ ℕ) :
    (realP m).coeff a = (if exp2 m 0 = a then 1 else 0) +
      (if exp2 0 m = a then -1 else 0) := by
  simp only [realP, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]

theorem support_realP (m : ℕ) (hm : 0 < m) :
    (realP m).support = {exp2 m 0, exp2 0 m} := by
  have h := endpoints_distinct m hm
  ext a
  rw [MvPolynomial.mem_support_iff, coeff_realP]
  by_cases h₁ : exp2 m 0 = a
  · subst a
    simp [h.symm]
  · by_cases h₂ : exp2 0 m = a
    · subst a
      simp [h]
    · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]

theorem support_realP_subset (m : ℕ) (hm : 0 < m) :
    (realP m).support ⊆ prescribed m := by
  rw [support_realP m hm]
  simp [prescribed, Finset.insert_subset_iff]

theorem eval_exp2 (a b : ℕ) (r : ℝ) (z : Fin 2 → ℝ) :
    MvPolynomial.eval z (MvPolynomial.monomial (exp2 a b) r) =
      r*(z 0^a*z 1^b) := by
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_fintype (exp2 a b) (fun i n => z i^n) (fun _ => pow_zero _),
    Fin.prod_univ_two, exp2_zero, exp2_one]

theorem eval_realP (m : ℕ) (z : Fin 2 → ℝ) :
    MvPolynomial.eval z (realP m) = z 0^m - z 1^m := by
  simp [realP, eval_exp2, sub_eq_add_neg]

/-- For even m the two powers have values in [0,1], not [-1,1]. -/
theorem real_cube_bound (m : ℕ) (hm : Even m) (x y : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x^m-y^m| ≤ 1 := by
  have hx0 := hm.pow_nonneg x
  have hy0 := hm.pow_nonneg y
  have hx1 : x^m ≤ 1 := by
    calc
      _ = |x^m| := (abs_of_nonneg hx0).symm
      _ = |x|^m := abs_pow _ _
      _ ≤ _ := pow_le_one₀ (abs_nonneg _) hx
  have hy1 : y^m ≤ 1 := by
    calc
      _ = |y^m| := (abs_of_nonneg hy0).symm
      _ = |y|^m := abs_pow _ _
      _ ≤ _ := pow_le_one₀ (abs_nonneg _) hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def RealCube := {z : Fin 2 → ℝ // ∀ i, |z i| ≤ 1}

theorem realP_maximum (m : ℕ) (hm : 0 < m) (he : Even m) :
    IsGreatest (Set.range fun z : RealCube =>
      |MvPolynomial.eval z.val (realP m)|) 1 := by
  constructor
  · let z : RealCube := ⟨fun i => if i=0 then 1 else 0, by intro i; change |if i=0 then (1:ℝ) else 0| ≤ 1; split <;> norm_num⟩
    refine ⟨z, ?_⟩
    change |MvPolynomial.eval z.val (realP m)| = 1
    rw [eval_realP]
    simp [z, zero_pow hm.ne']
  · rintro _ ⟨z, rfl⟩
    change |MvPolynomial.eval z.val (realP m)| ≤ 1
    rw [eval_realP]
    exact real_cube_bound m he _ _ (z.property 0) (z.property 1)

noncomputable def realCoefficientNorm (P : MvPolynomial (Fin 2) ℝ) (q : ℝ) : ℝ :=
  Real.rpow (∑ a ∈ P.support, Real.rpow |P.coeff a| q) (1/q)

theorem realCoefficientNorm_exact (m : ℕ) (hm : 0 < m) :
    realCoefficientNorm (realP m) (Witness.bhExponent m) =
      Real.rpow 2 (((m : ℝ)+1)/(2*(m:ℝ))) := by
  have h := endpoints_distinct m hm
  unfold realCoefficientNorm
  rw [support_realP m hm, Finset.sum_insert (by simp [h]), Finset.sum_singleton]
  simp [coeff_realP, h, h.symm]
  norm_num only [one_add_one_eq_two]
  congr 1
  unfold Witness.bhExponent
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hmR]

theorem realCoefficientNorm_gt_one (m : ℕ) (hm : 0 < m) :
    1 < realCoefficientNorm (realP m) (Witness.bhExponent m) := by
  rw [realCoefficientNorm_exact m hm]
  exact Real.one_lt_rpow (by norm_num) (by positivity)

end BHProgressions.RealObstruction

#print axioms BHProgressions.RealObstruction.prescribed_degree
#print axioms BHProgressions.RealObstruction.prescribed_no_midpoint
#print axioms BHProgressions.RealObstruction.realP_homogeneous
#print axioms BHProgressions.RealObstruction.support_realP_subset
#print axioms BHProgressions.RealObstruction.eval_realP
#print axioms BHProgressions.RealObstruction.realP_maximum
#print axioms BHProgressions.RealObstruction.realCoefficientNorm_exact
#print axioms BHProgressions.RealObstruction.realCoefficientNorm_gt_one
