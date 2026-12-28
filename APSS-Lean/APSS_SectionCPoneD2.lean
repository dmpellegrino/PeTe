import APSS_SectionCPoneCrossing
import APSS_TheoremBInfinityOutput
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Quasi-norm input exponents at most one are controlled by the largest
matrix coefficient for an infinity output exponent. -/
theorem matrixToInfinity_small_bound {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hA : ∀ i j, |A i j| ≤ C) : matrixToInfinity r A ≤ C := by
  unfold matrixToInfinity
  letI : Nonempty (MatrixTestBall n r) := ⟨matrixTestZero n r hr⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  apply absMaxOn_le _ _ hC
  intro i _
  calc
    _ ≤ ∑ j, |A i j*x.val j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, C*|x.val j| := by
      simp_rw [abs_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
    _ = C*(∑ j, |x.val j|) := by rw [Finset.mul_sum]
    _ ≤ C := by
      apply mul_le_of_le_one_right hC
      simpa only [Real.rpow_one] using gridLP_unit_mono x.val hr hr1 x.property

/-- In crossing, D2 at p=1 is bounded by D1 squared, including the
quasi-norm exponents q*/2≤1. -/
theorem theoremC_pone_crossing_D2 {q : ℝ} (hq2 : 2 ≤ q)
    (A : ℕ → ℕ → ℝ)
    (hD : infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (q/2) < ⊤) :
    (⨆ N : ℕ, ENNReal.ofReal (matrixToInfinity ((q/(q-1))/2) (fun (j i : Fin N) => (A i j)^2))) < ⊤ := by
  let C := (infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (q/2)).toReal
  have hq : 1 < q := by linarith
  have hr : 0 < (q/(q-1))/2 := by positivity
  have hr1 : (q/(q-1))/2 ≤ 1 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (div_le_iff₀ (by linarith : 0<q-1)).mpr
    linarith
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  apply iSup_le
  intro N
  apply ENNReal.ofReal_le_ofReal
  apply matrixToInfinity_small_bound _ hr hr1 ENNReal.toReal_nonneg
  intro j i
  let B : Fin N → Fin N → ℝ := fun i j => (A i j)^2
  have hmat : matrixOperator (1/2) (q/2) B ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal hD.ne]
    exact le_iSup (fun N : ℕ => ENNReal.ofReal (matrixOperator (1/2) (q/2)
      (fun (i j : Fin N) => (A i j)^2))) N
  exact (abs_le_absMaxOn Finset.univ (fun ij : Fin N × Fin N => B ij.1 ij.2) (Finset.mem_univ (i,j))).trans
    ((theoremB_entry_le_operator B (by norm_num) (by positivity)).trans hmat)

/-- The rank term in the subquadratic endpoint uniformly bounds every
full column ℓ_s norm, hence the redundant dual square function D2. -/
theorem theoremC_pone_subquadratic_D2 {q : ℝ} (hq : 1 < q) (hq2 : q < 2)
    (A : ℕ → ℕ → ℝ) (hL : infiniteRankedColumnValue A (2*q/(2-q)) < ⊤) :
    (⨆ N : ℕ, ENNReal.ofReal (matrixToInfinity ((q/(q-1))/2) (fun (j i : Fin N) => (A i j)^2))) < ⊤ := by
  let s := 2*q/(2-q)
  let r := (q/(q-1))/2
  let L := (infiniteRankedColumnValue A s).toReal
  let C := L/Real.sqrt (Real.log 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : 1 < r := by
    dsimp [r]
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (lt_div_iff₀ (by linarith : 0<q-1)).mpr
    linarith
  have ht : r/(r-1)=s/2 := by
    have he : r-1 = (2-q)/(2*(q-1)) := by
      dsimp [r]
      field_simp [show q-1 ≠ 0 by linarith]
      <;> ring
    rw [he]
    dsimp [r,s]
    field_simp [show q-1 ≠ 0 by linarith,show 2-q ≠ 0 by linarith]
    <;> ring
  have hst : 1 ≤ s/2 := by
    dsimp [s]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_div_iff₀ (by linarith : 0<2-q)).mpr
    linarith
  have hκ : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hC : 0 ≤ C := div_nonneg ENNReal.toReal_nonneg hκ.le
  have hcrit : infiniteRankedColumnCriterion A s L := (infiniteRankedColumnValue_le_iff A s L).mp
    (by rw [ENNReal.ofReal_toReal hL.ne])
  have hcol (N j : ℕ) : sectionColumnNorm A s N j ≤ C := by
    have hJ : ({j} : Finset ℕ).Nonempty := Finset.singleton_nonempty j
    obtain ⟨i,hi,H⟩ := hcrit {j} hJ
    have E : i=j := Finset.mem_singleton.mp hi
    subst i
    simp only [Finset.card_singleton,Nat.cast_one,show (1:ℝ)+1=2 by norm_num] at H
    have H' : ENNReal.ofReal (sectionColumnNorm A s N j)*ENNReal.ofReal (Real.sqrt (Real.log 2)) ≤ ENNReal.ofReal L :=
      (mul_le_mul_right' (le_iSup (fun N => ENNReal.ofReal (sectionColumnNorm A s N j)) N) _).trans H
    rw [← ENNReal.ofReal_mul (sectionColumnNorm_nonneg A s N j)] at H'
    exact (le_div_iff₀ hκ).mpr ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H')
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C^2))
  apply iSup_le
  intro N
  apply ENNReal.ofReal_le_ofReal
  by_cases hN : N=0
  · subst N
    unfold matrixToInfinity
    letI : Nonempty (MatrixTestBall 0 r) := ⟨matrixTestZero 0 r (by linarith)⟩
    simp [absMaxOn,Finset.univ_eq_empty,sq_nonneg]
  · rw [matrixToInfinity_dual (Nat.pos_of_ne_zero hN) _ hr,ht,
      theoremB_small_input_operator (Nat.pos_of_ne_zero hN) _ (by norm_num) (by norm_num)
      hst]
    unfold gridWeakColumnSup
    letI : Nonempty (Fin N) := ⟨⟨0,Nat.pos_of_ne_zero hN⟩⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    have hE : (∑ i : Fin N, |(A i j)^2|^(s/2))^(1/(s/2)) = (sectionColumnNorm A s N j)^2 := by
      unfold sectionColumnNorm
      have he (i : Fin N) : |(A i j)^2|^(s/2) = |A i j|^s := by
        rw [abs_pow,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring
      simp_rw [he]
      rw [← Real.rpow_natCast (x := (∑ i : Fin N, |A i j|^s)^(1/s)) (n := 2),← Real.rpow_mul (by positivity)]
      congr 1
      field_simp
      <;> norm_num
    change (∑ i : Fin N, |(A i j)^2|^(s/2))^(1/(s/2)) ≤ C^2
    rw [hE]
    exact pow_le_pow_left₀ (sectionColumnNorm_nonneg A s N j) (hcol N j) 2

#print axioms matrixToInfinity_small_bound
#print axioms theoremC_pone_crossing_D2
#print axioms theoremC_pone_subquadratic_D2
end
end APSS
