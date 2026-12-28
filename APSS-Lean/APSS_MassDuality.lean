module
public import APSS_ConnectedMassAssembly
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 1000000

/-- Attainment in finite-dimensional real Hölder duality, with zeros allowed. -/
theorem finite_power_dual_attains {ι : Type*} [Fintype ι] (z : ι → ℝ)
    {q v : ℝ} (hqv : q.HolderConjugate v) :
    ∃ y : ι → ℝ, (∑ i, |y i|^v ≤ 1) ∧
      ∑ i, z i*y i = (∑ i, |z i|^q)^(1/q) := by
  classical
  have hq := hqv.left_pos
  have hv := hqv.right_pos
  let S := ∑ i, |z i|^q
  have hS : 0 ≤ S := by dsimp [S]; positivity
  rcases eq_or_lt_of_le hS with hzero | hpos
  · refine ⟨0,by simp [Real.zero_rpow hv.ne'],?_⟩
    change (∑ i, z i * (0:ℝ)) = S^(1/q)
    rw [← hzero,Real.zero_rpow hqv.one_div_ne_zero]
    simp
  let d := S^(1/v)
  have hd : 0 < d := Real.rpow_pos_of_pos hpos _
  let a : ι → ℝ := fun i => |z i|^(q-1)/d
  have ha (i : ι) : 0 ≤ a i := by dsimp [a]; positivity
  let y : ι → ℝ := fun i => if 0 ≤ z i then a i else -a i
  have hy (i : ι) : |y i| = a i := by
    by_cases h : 0 ≤ z i <;> simp [y,h,abs_of_nonneg (ha i)]
  have hz (i : ι) : z i*y i = |z i| *a i := by
    by_cases h : 0 ≤ z i
    · simp [y,h,abs_of_nonneg h]
    · have hn : z i ≤ 0 := le_of_lt (lt_of_not_ge h)
      simp [y,h,abs_of_nonpos hn]
  have hdV : d^v = S := by
    dsimp [d]; rw [← Real.rpow_mul hS,one_div_mul_cancel hv.ne',Real.rpow_one]
  have hq1 : 0 ≤ q-1 := hqv.sub_one_pos.le
  refine ⟨y,?_ ,?_⟩
  · simp_rw [hy,a,Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hd.le,
      ← Real.rpow_mul (abs_nonneg _),hqv.sub_one_mul_conj,← Finset.sum_div]
    change S/d^v ≤ 1
    rw [hdV,div_self hpos.ne']
  · -- Factor the common denominator after multiplying the powers.
    have H (i : ι) : |z i| *a i = |z i|^q/d := by
      dsimp [a]
      rw [← mul_div_assoc]
      have he : |z i| * |z i|^(q-1) = |z i|^q := by
        calc
          _ = |z i|^(1:ℝ) *|z i|^(q-1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1) hq1, show (1:ℝ)+(q-1)=q by ring]
      rw [he]
    simp_rw [hz,H,← Finset.sum_div]
    change S/d = S^(1/q)
    apply (div_eq_iff hd.ne').mpr
    dsimp [d]
    rw [← Real.rpow_add hpos]
    have he : 1/q+1/v=1 := by simpa [one_div] using hqv.inv_add_inv_eq_one
    rw [he,Real.rpow_one]

/-- Equivalence of the bilinear supremum bound and the concrete operator
norm used elsewhere in this formalization (the needed implication). -/
theorem matrixOperator_le_of_massBilinear {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {p q v C : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v) (hC : 0 ≤ C)
    (h : ∀ x : Fin n → ℝ, ∀ y : Fin m → ℝ, (∑ j, |x j|^p ≤ 1) →
      (∑ i, |y i|^v ≤ 1) → |massBilinear M x y| ≤ C) :
    matrixOperator p q M ≤ C := by
  have hq := hqv.left_pos
  have H (x : MatrixTestBall n p) : (∑ i, |∑ j, M i j*x.val j|^q)^(1/q) ≤ C := by
    let z := fun i => ∑ j, M i j*x.val j
    obtain ⟨y,hy,he⟩ := finite_power_dual_attains z hqv
    have hB : massBilinear M x.val y = ∑ i, z i*y i := by
      unfold massBilinear
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.sum_mul _ _ _).symm
    have hb := h x.val y x.property hy
    rw [hB,he,abs_of_nonneg (by positivity)] at hb
    exact hb
  have hP : matrixPowerSup p q M ≤ C^q := by
    letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
    unfold matrixPowerSup
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) (H x) hq.le
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hq.ne',Real.rpow_one] at h'
    exact h'
  unfold matrixOperator
  have h' := Real.rpow_le_rpow (matrixPowerSup_nonneg hp hq M) hP (by positivity : 0 ≤ 1/q)
  rwa [← Real.rpow_mul hC,mul_one_div_cancel hq.ne',Real.rpow_one] at h'

#print axioms finite_power_dual_attains
#print axioms matrixOperator_le_of_massBilinear
end APSS
