import APSS_TheoremBCrossingEndpoint

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators
namespace APSS
noncomputable section

/-- The scale in APSS Theorem B for finite interior crossing exponents. -/
def theoremBCrossingScale {m n : ℕ} (p q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  gridSquareFunctionSup p q A +
    gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i => A i j) +
    theoremBEntryMean A

/-- The exact deterministic row/column scale in the LS crossing theorem. -/
def theoremBLSScale {m n : ℕ} (p q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  gridWeakColumnSup q A + gridWeakColumnSup (p/(p-1)) (fun j i => A i j) +
    theoremBEntryMean A

theorem theoremBCrossingScale_eq_LS {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q) :
    theoremBCrossingScale p q A = theoremBLSScale p q A := by
  unfold theoremBCrossingScale theoremBLSScale
  rw [theoremB_crossing_D1 hn A (by linarith) hp2 hq2,
      theoremB_crossing_D2 hm A hp hp2 hq2]

/-- The whole lower bound in the remaining interior crossing region, with an
absolute positive constant. It does not require the LS upper bound. -/
theorem theoremB_crossing_lower {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    (min (gaussianMomentFactor 1) 1 / 3)*theoremBCrossingScale p q A ≤
      ∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n) := by
  let d := gridSquareFunctionSup p q A +
    gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i => A i j)
  let e := theoremBEntryMean A
  let c := min (gaussianMomentFactor 1) 1
  let E := ∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)
  have h1 : gaussianMomentFactor 1 * d ≤ 2*E := theoremB_D1D2_lower A hp hq
  have h2 : e ≤ E := theoremB_entry_mean_lower A (by linarith) hq.le
  have hd : 0 ≤ d := add_nonneg
    (gridSquareFunctionSup_nonneg A (by linarith) (by linarith))
    (gridSquareFunctionSup_nonneg _ (by positivity) (by positivity))
  have he : 0 ≤ e := integral_nonneg (fun z => absMaxOn_nonneg _ _)
  have h3 : c*d ≤ 2*E :=
    (mul_le_mul_of_nonneg_right (min_le_left (gaussianMomentFactor 1) 1) hd).trans h1
  have h4 : c*e ≤ E := (mul_le_mul_of_nonneg_right (min_le_right (gaussianMomentFactor 1) 1) he).trans (by simpa using h2)
  change (c/3)*(d+e) ≤ E
  linarith

theorem theoremB_crossing_lower_constant_pos : 0 < min (gaussianMomentFactor 1) 1 / 3 :=
  div_pos (lt_min gaussianMomentFactor_one_pos (by norm_num)) (by norm_num)

/-- The exact missing dimension-free Gaussian crossing estimate, as a named
proposition, not a declared axiom. It is Theorem 2 of LS as invoked in V68. -/
def LSFiniteCrossingUpper (p q : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (A : Fin m → Fin n → ℝ),
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      C*theoremBLSScale p q A

/-- No loss of constants, dimension dependence, or comparability terms when
translating the LS crossing upper statement into APSS V68. -/
theorem theoremB_crossing_upper_iff_LS {p q : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q) :
    LSFiniteCrossingUpper p q ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
        (A : Fin m → Fin n → ℝ),
        (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
          C*theoremBCrossingScale p q A := by
  unfold LSFiniteCrossingUpper
  constructor
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,?_⟩
    intro m n hm hn A
    rw [theoremBCrossingScale_eq_LS hm hn A hp hp2 hq2]
    exact H m n hm hn A
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,?_⟩
    intro m n hm hn A
    rw [← theoremBCrossingScale_eq_LS hm hn A hp hp2 hq2]
    exact H m n hm hn A

/-- Theorem B crossing: lower estimate unconditional, upper explicitly dependent
on the unformalized LS theorem. -/
theorem theoremB_crossing_two_sided_of_LS {p q : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q)
    (hLS : LSFiniteCrossingUpper p q) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (A : Fin m → Fin n → ℝ),
      c*theoremBCrossingScale p q A ≤
        (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
      (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
        C*theoremBCrossingScale p q A := by
  obtain ⟨C,hC,H⟩ := (theoremB_crossing_upper_iff_LS hp hp2 hq2).mp hLS
  exact ⟨_, C, theoremB_crossing_lower_constant_pos, hC,
    fun m n hm hn A => ⟨theoremB_crossing_lower A hp (by linarith), H m n hm hn A⟩⟩

#print axioms theoremBCrossingScale_eq_LS
#print axioms theoremB_crossing_lower
#print axioms theoremB_crossing_lower_constant_pos
#print axioms theoremB_crossing_upper_iff_LS
#print axioms theoremB_crossing_two_sided_of_LS
end
end APSS
