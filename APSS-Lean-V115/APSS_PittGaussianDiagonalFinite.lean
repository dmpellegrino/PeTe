import APSS_SectionEquality
import APSS_MatrixSupremaMoments
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Zero-based version of log(j+1)^(1/4), j >= 1. -/
def pittDiagRoot (n : ℕ) : ℝ := Real.sqrt (Real.sqrt (Real.log ((n:ℝ)+2)))
def pittDiagWeight (n : ℕ) : ℝ := (pittDiagRoot n)⁻¹

theorem pittDiagRoot_pos (n : ℕ) : 0 < pittDiagRoot n := by
  unfold pittDiagRoot
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.log_pos (by have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _; linarith : 1 < (n:ℝ)+2)))

theorem pittDiagWeight_pos (n : ℕ) : 0 < pittDiagWeight n := inv_pos.mpr (pittDiagRoot_pos n)

theorem pittDiagRoot_mono : Monotone pittDiagRoot := by
  intro n m h
  unfold pittDiagRoot
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)

theorem pittDiagWeight_anti : Antitone pittDiagWeight := by
  intro n m h
  unfold pittDiagWeight
  exact (inv_le_inv₀ (pittDiagRoot_pos m) (pittDiagRoot_pos n)).mpr (pittDiagRoot_mono h)

theorem pittDiagRoot_sq (n : ℕ) :
    pittDiagRoot n ^ 2 = Real.sqrt (Real.log ((n:ℝ)+2)) := by
  unfold pittDiagRoot
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

theorem pittDiagRoot_four (n : ℕ) :
    pittDiagRoot n ^ 4 = Real.log ((n:ℝ)+2) := by
  rw [show pittDiagRoot n ^ 4 = (pittDiagRoot n ^ 2)^2 by ring, pittDiagRoot_sq,
    Real.sq_sqrt (Real.log_nonneg (by have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _; linarith))]

theorem pittDiagRoot_unbounded (B : ℝ) : ∃ n : ℕ, B < pittDiagRoot n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp ((max B 0) ^ (4:ℕ)))
  refine ⟨n,?_⟩
  have hlog : (max B 0)^4 < Real.log ((n:ℝ)+2) := by
    have H : Real.exp ((max B 0)^4) < (n:ℝ)+2 := by linarith
    have h := Real.log_lt_log (Real.exp_pos _) H
    rwa [Real.log_exp] at h
  by_contra! h
  have H := pow_le_pow_left₀ (pittDiagRoot_pos n).le (h.trans (le_max_left B 0)) 4
  rw [pittDiagRoot_four] at H
  linarith

theorem pittDiagWeight_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, pittDiagWeight n ≤ ε := by
  obtain ⟨N,hN⟩ := pittDiagRoot_unbounded ε⁻¹
  refine ⟨N,fun n hn=>?_⟩
  unfold pittDiagWeight
  have H : ε⁻¹ ≤ pittDiagRoot n := hN.le.trans (pittDiagRoot_mono hn)
  have H' := (inv_le_inv₀ (pittDiagRoot_pos n) (inv_pos.mpr hε)).mpr H
  simpa using H'

def pittDiagMatrix (d : ℕ → ℝ) (i j : ℕ) : ℝ := if i=j then d i else 0

/-- Diagonal finite section estimate for p <= q. -/
theorem pitt_diag_finite_bound (d : ℕ → ℝ) {p q C : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) (n : ℕ) :
    matrixOperator p q (fun (i j : Fin n) => pittDiagMatrix d i j) ≤ C := by
  classical
  have hq : 0 < q := hp.trans_le hpq
  let A : Fin n → Fin n → ℝ := fun i j=>pittDiagMatrix d i j
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  have H : matrixPowerSup p q A ≤ C^q := by
    unfold matrixPowerSup
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have hrow (i : Fin n) : matrixRowPower q (A i) x.val = |d i*x.val i|^q := by
      unfold matrixRowPower
      have E : (∑ j : Fin n, A i j*x.val j)=d i*x.val i := by
        simp [A,pittDiagMatrix,ite_mul,Fin.val_inj]
      rw [E]
    simp_rw [hrow]
    calc
      _ ≤ C^q * (∑ i : Fin n, |x.val i|^q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hd i) hq.le) (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ C^q := by
        apply mul_le_of_le_one_right (Real.rpow_nonneg hC _)
        refine (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow_of_exponent_ge'
          (abs_nonneg _) (matrixTest_abs_le_one hp x i) hp.le hpq)).trans x.property
  change matrixOperator p q A ≤ C
  exact (Real.rpow_le_rpow_iff (matrixOperator_nonneg hp hq A) hC hq).mp
    (by rwa [matrixOperator_pow hp hq])

theorem pitt_diag_actual_bound (d : ℕ → ℝ) {p q C : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) :
    infiniteMatrixBound (pittDiagMatrix d) p q C := by
  exact (sectionOperator_bound_iff _ hp (hp.trans_le hpq) hC).mp
    (pitt_diag_finite_bound d hp hpq hC hd)

/-- The deterministic example is a norm limit of its finite diagonal truncations.
The truncation error matrix is identically zero on the first N rows and columns. -/
theorem pitt_diag_finite_rank_approximation {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, infiniteMatrixBound
      (fun i j => pittDiagMatrix pittDiagWeight i j -
        (if i<N ∧ j<N then pittDiagMatrix pittDiagWeight i j else 0)) p q ε := by
  obtain ⟨N,hN⟩ := pittDiagWeight_tail ε hε
  refine ⟨N,?_⟩
  let d : ℕ → ℝ := fun i => if i<N then 0 else pittDiagWeight i
  have E : (fun i j => pittDiagMatrix pittDiagWeight i j -
        (if i<N ∧ j<N then pittDiagMatrix pittDiagWeight i j else 0)) = pittDiagMatrix d := by
    funext i j
    by_cases h : i=j
    · subst j; by_cases h' : i<N <;> simp [pittDiagMatrix,d,h']
    · simp [pittDiagMatrix,d,h]
  rw [E]
  apply pitt_diag_actual_bound d hp hpq hε.le
  intro i
  by_cases h : i<N
  · simp [d,h,hε.le]
  · simpa [d,h,abs_of_pos (pittDiagWeight_pos i)] using hN i (Nat.le_of_not_gt h)


#print axioms pittDiagWeight_tail
#print axioms pitt_diag_finite_bound
#print axioms pitt_diag_actual_bound
#print axioms pitt_diag_finite_rank_approximation
end
end APSS
