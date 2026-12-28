import APSS_SectionInfinityNorms
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 250000

/-- A bounded infinite matrix into ℓ∞, with absolute convergence of each row. -/
def infiniteMatrixBoundToInfinity (M : ℕ → ℕ → ℝ) (p S : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, Summable (fun j=>|x j|^p) → (∑' j,|x j|^p) ≤ 1 →
    (∀ i, Summable (fun j=>|M i j*x j|)) ∧ ∀ i, |∑' j,M i j*x j| ≤ S

/-- A bounded infinite matrix on the unit cube into ℓq, including q<1. -/
def infiniteMatrixBoundFromInfinity (M : ℕ → ℕ → ℝ) (q S : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, (∀ j,|x j| ≤ 1) →
    (∀ i, Summable (fun j=>|M i j*x j|)) ∧
    Summable (fun i=>|∑' j,M i j*x j|^q) ∧
    (∑' i,|∑' j,M i j*x j|^q) ≤ S^q

/-- A bounded infinite matrix from ℓ∞ into ℓ∞. -/
def infiniteMatrixBoundInfinityInfinity (M : ℕ → ℕ → ℝ) (S : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, (∀ j,|x j| ≤ 1) →
    (∀ i, Summable (fun j=>|M i j*x j|)) ∧ ∀ i,|∑' j,M i j*x j| ≤ S

theorem infinity_finite_row_test_bound {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (hx : ∀ j,|x j|≤1) (i : Fin m) :
    |∑ j,A i j*x j| ≤ ∑ j,|A i j| := by
  calc
    _ ≤ ∑ j,|A i j*x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j _=>by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx j)

theorem matrixToInfinity_bdd_actual {m n : ℕ} {p : ℝ} (hp : 0<p) (A : Fin m → Fin n → ℝ) :
    BddAbove (Set.range fun x : MatrixTestBall n p => absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j)) := by
  refine ⟨∑ i,∑ j,|A i j|,?_⟩
  rintro _ ⟨x,rfl⟩
  apply absMaxOn_le _ _ (by positivity)
  intro i _
  exact (infinity_finite_row_test_bound A x.val (matrixTest_abs_le_one hp x) i).trans
    (Finset.single_le_sum (f:=fun i=>∑ j,|A i j|) (fun i _=>by positivity) (Finset.mem_univ i))

theorem matrixFromInfinity_bdd_actual {m n : ℕ} {q : ℝ} (hq : 0<q) (A : Fin m → Fin n → ℝ) :
    BddAbove (Set.range fun x : MatrixCube n => (∑ i,|∑ j,A i j*x.val j|^q)^(1/q)) := by
  refine ⟨(∑ i,(∑ j,|A i j|)^q)^(1/q),?_⟩
  rintro _ ⟨x,rfl⟩
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact Finset.sum_le_sum fun i _=>Real.rpow_le_rpow (abs_nonneg _)
    (infinity_finite_row_test_bound A x.val x.property i) hq.le

theorem matrixInfinityToInfinity_bdd_actual {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    BddAbove (Set.range fun x : MatrixCube n=>absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j)) := by
  refine ⟨∑ i,∑ j,|A i j|,?_⟩
  rintro _ ⟨x,rfl⟩
  apply absMaxOn_le _ _ (by positivity)
  intro i _
  exact (infinity_finite_row_test_bound A x.val x.property i).trans
    (Finset.single_le_sum (f:=fun i=>∑ j,|A i j|) (fun i _=>by positivity) (Finset.mem_univ i))

theorem sectionOperator_toInfinity_bound_iff (M : ℕ → ℕ → ℝ) {p S : ℝ} (hp : 0<p) (hS : 0≤S) :
    (∀ n : ℕ, matrixToInfinity p (fun (i j : Fin n)=>M i j) ≤ S) ↔ infiniteMatrixBoundToInfinity M p S := by
  constructor
  · intro h x hx hsum
    apply section_output_infinity M x hS
    intro N z hz i hi
    let Z : MatrixTestBall N p := ⟨fun j=>z j,by
      rw [Fin.sum_univ_eq_sum_range (fun j=>|z j|^p)]
      exact (Finset.sum_le_sum (fun j hj=>Real.rpow_le_rpow (abs_nonneg _) (hz j (Finset.mem_range.mp hj)) hp.le)).trans
        ((hx.sum_le_tsum (Finset.range N) (fun _ _=>by positivity)).trans hsum)⟩
    rw [← Fin.sum_univ_eq_sum_range (fun j=>M i j*z j)]
    let A : Fin N → Fin N → ℝ := fun i j=>M i j
    have HT : absMaxOn Finset.univ (fun k=>∑ j : Fin N,A k j*Z.val j) ≤ matrixToInfinity p A :=
      le_csSup (matrixToInfinity_bdd_actual hp A) (Set.mem_range_self Z)
    have Hrow := abs_le_absMaxOn Finset.univ (fun k=>∑ j : Fin N,A k j*Z.val j)
      (Finset.mem_univ (⟨i,hi⟩ : Fin N))
    exact Hrow.trans (HT.trans (h N))
  · intro h n
    letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
    unfold matrixToInfinity
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    let z := sectionExtension x.val
    have hs : Summable (fun j=>|z j|^p) := sectionExtension_summable x.val (fun _ t=>|t|^p)
      (fun _=>by simp [Real.zero_rpow hp.ne'])
    have hsum : (∑' j,|z j|^p) ≤ 1 := by
      rw [sectionExtension_tsum x.val (fun _ t=>|t|^p) (fun _=>by simp [Real.zero_rpow hp.ne'])]
      exact x.property
    obtain ⟨_,H⟩ := h z hs hsum
    apply absMaxOn_le _ _ hS
    intro i _
    have hh := H i
    rw [sectionExtension_tsum x.val (fun j t=>M i j*t) (fun _=>mul_zero _)] at hh
    exact hh

theorem sectionOperator_fromInfinity_bound_iff (M : ℕ → ℕ → ℝ) {q S : ℝ} (hq : 0<q) (hS : 0≤S) :
    (∀ n : ℕ, matrixFromInfinity q (fun (i j : Fin n)=>M i j) ≤ S) ↔ infiniteMatrixBoundFromInfinity M q S := by
  constructor
  · intro h x hx
    apply section_output_power M x hq hS
    intro N z hz
    let Z : MatrixCube N := ⟨fun j=>z j,fun j=>(hz j j.isLt).trans (hx j)⟩
    have H := (le_csSup (matrixFromInfinity_bdd_actual hq (fun (i j : Fin N)=>M i j)) (Set.mem_range_self Z)).trans (h N)
    have HH : (∑ i : Fin N,|∑ j : Fin N,M i j*z j|^q)^(1/q) ≤ S := H
    have HH' := Real.rpow_le_rpow (by positivity) HH hq.le
    rw [← Real.rpow_mul (by positivity),show 1/q*q=1 by field_simp,Real.rpow_one] at HH'
    rw [Fin.sum_univ_eq_sum_range (fun i=>|∑ j : Fin N,M i j*z j|^q)] at HH'
    have hinner (i : ℕ) : (∑ j : Fin N,M i j*z j) = ∑ j ∈ Finset.range N,M i j*z j :=
      Fin.sum_univ_eq_sum_range (fun j=>M i j*z j) N
    simp_rw [hinner] at HH'
    exact HH' 
  · intro h n
    letI : Nonempty (MatrixCube n) := ⟨matrixCubeZero n⟩
    unfold matrixFromInfinity
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    let z := sectionExtension x.val
    have hz (j : ℕ) : |z j| ≤ 1 := by
      by_cases hj : j<n
      · simpa [z,sectionExtension,hj] using x.property ⟨j,hj⟩
      · simp [z,sectionExtension,hj]
    obtain ⟨_,hs,H⟩ := h z hz
    have HH := (hs.sum_le_tsum (Finset.range n) (fun _ _=>by positivity)).trans H
    have he (i : ℕ) : (∑' j,M i j*z j) = ∑ j : Fin n,M i j*x.val j :=
      sectionExtension_tsum x.val (fun j t=>M i j*t) (fun _=>mul_zero _)
    simp_rw [he] at HH
    rw [← Fin.sum_univ_eq_sum_range (fun i=>|∑ j : Fin n,M i j*x.val j|^q)] at HH
    have HH' := Real.rpow_le_rpow (by positivity) HH (by positivity : 0≤1/q)
    rw [← Real.rpow_mul hS,show q*(1/q)=1 by field_simp,Real.rpow_one] at HH'
    exact HH'

theorem sectionOperator_infinityInfinity_bound_iff (M : ℕ → ℕ → ℝ) {S : ℝ} (hS : 0≤S) :
    (∀ n : ℕ, matrixInfinityToInfinity (fun (i j : Fin n)=>M i j) ≤ S) ↔ infiniteMatrixBoundInfinityInfinity M S := by
  constructor
  · intro h x hx
    apply section_output_infinity M x hS
    intro N z hz i hi
    let Z : MatrixCube N := ⟨fun j=>z j,fun j=>(hz j j.isLt).trans (hx j)⟩
    rw [← Fin.sum_univ_eq_sum_range (fun j=>M i j*z j)]
    let A : Fin N → Fin N → ℝ := fun i j=>M i j
    have HT : absMaxOn Finset.univ (fun k=>∑ j : Fin N,A k j*Z.val j) ≤ matrixInfinityToInfinity A :=
      le_csSup (matrixInfinityToInfinity_bdd_actual A) (Set.mem_range_self Z)
    have Hrow := abs_le_absMaxOn Finset.univ (fun k=>∑ j : Fin N,A k j*Z.val j)
      (Finset.mem_univ (⟨i,hi⟩ : Fin N))
    exact Hrow.trans (HT.trans (h N))
  · intro h n
    letI : Nonempty (MatrixCube n) := ⟨matrixCubeZero n⟩
    unfold matrixInfinityToInfinity
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    let z := sectionExtension x.val
    have hz (j : ℕ) : |z j| ≤ 1 := by
      by_cases hj : j<n
      · simpa [z,sectionExtension,hj] using x.property ⟨j,hj⟩
      · simp [z,sectionExtension,hj]
    obtain ⟨_,H⟩ := h z hz
    apply absMaxOn_le _ _ hS
    intro i _
    have hh := H i
    rw [sectionExtension_tsum x.val (fun j t=>M i j*t) (fun _=>mul_zero _)] at hh
    exact hh

theorem infiniteSectionNormToInfinity_le_iff (M : ℕ → ℕ → ℝ) {p S : ℝ} (hp : 0<p) (hS : 0≤S) :
    infiniteSectionNormToInfinity M p ≤ ENNReal.ofReal S ↔ infiniteMatrixBoundToInfinity M p S := by
  rw [←sectionOperator_toInfinity_bound_iff M hp hS]
  simp only [infiniteSectionNormToInfinity,iSup_le_iff,ENNReal.ofReal_le_ofReal_iff hS]

theorem infiniteSectionNormFromInfinity_le_iff (M : ℕ → ℕ → ℝ) {q S : ℝ} (hq : 0<q) (hS : 0≤S) :
    infiniteSectionNormFromInfinity M q ≤ ENNReal.ofReal S ↔ infiniteMatrixBoundFromInfinity M q S := by
  rw [←sectionOperator_fromInfinity_bound_iff M hq hS]
  simp only [infiniteSectionNormFromInfinity,iSup_le_iff,ENNReal.ofReal_le_ofReal_iff hS]

theorem infiniteSectionNormInfinityInfinity_le_iff (M : ℕ → ℕ → ℝ) {S : ℝ} (hS : 0≤S) :
    infiniteSectionNormInfinityInfinity M ≤ ENNReal.ofReal S ↔ infiniteMatrixBoundInfinityInfinity M S := by
  rw [←sectionOperator_infinityInfinity_bound_iff M hS]
  simp only [infiniteSectionNormInfinityInfinity,iSup_le_iff,ENNReal.ofReal_le_ofReal_iff hS]

theorem infiniteSectionNormToInfinity_finite_iff (M : ℕ → ℕ → ℝ) {p : ℝ} (hp : 0<p) :
    infiniteSectionNormToInfinity M p < ⊤ ↔ ∃ S : ℝ, 0≤S ∧ infiniteMatrixBoundToInfinity M p S := by
  constructor
  · intro h
    refine ⟨(infiniteSectionNormToInfinity M p).toReal,ENNReal.toReal_nonneg,(infiniteSectionNormToInfinity_le_iff M hp ENNReal.toReal_nonneg).mp ?_⟩
    rw [ENNReal.ofReal_toReal h.ne]
  · rintro ⟨S,hS,h⟩
    exact ((infiniteSectionNormToInfinity_le_iff M hp hS).mpr h).trans_lt ENNReal.ofReal_lt_top

theorem infiniteSectionNormFromInfinity_finite_iff (M : ℕ → ℕ → ℝ) {q : ℝ} (hq : 0<q) :
    infiniteSectionNormFromInfinity M q < ⊤ ↔ ∃ S : ℝ, 0≤S ∧ infiniteMatrixBoundFromInfinity M q S := by
  constructor
  · intro h
    refine ⟨(infiniteSectionNormFromInfinity M q).toReal,ENNReal.toReal_nonneg,(infiniteSectionNormFromInfinity_le_iff M hq ENNReal.toReal_nonneg).mp ?_⟩
    rw [ENNReal.ofReal_toReal h.ne]
  · rintro ⟨S,hS,h⟩
    exact ((infiniteSectionNormFromInfinity_le_iff M hq hS).mpr h).trans_lt ENNReal.ofReal_lt_top

theorem infiniteSectionNormInfinityInfinity_finite_iff (M : ℕ → ℕ → ℝ) :
    infiniteSectionNormInfinityInfinity M < ⊤ ↔ ∃ S : ℝ, 0≤S ∧ infiniteMatrixBoundInfinityInfinity M S := by
  constructor
  · intro h
    refine ⟨(infiniteSectionNormInfinityInfinity M).toReal,ENNReal.toReal_nonneg,(infiniteSectionNormInfinityInfinity_le_iff M ENNReal.toReal_nonneg).mp ?_⟩
    rw [ENNReal.ofReal_toReal h.ne]
  · rintro ⟨S,hS,h⟩
    exact ((infiniteSectionNormInfinityInfinity_le_iff M hS).mpr h).trans_lt ENNReal.ofReal_lt_top

#print axioms infinity_finite_row_test_bound
#print axioms matrixToInfinity_bdd_actual
#print axioms matrixFromInfinity_bdd_actual
#print axioms matrixInfinityToInfinity_bdd_actual
#print axioms sectionOperator_toInfinity_bound_iff
#print axioms sectionOperator_fromInfinity_bound_iff
#print axioms sectionOperator_infinityInfinity_bound_iff
#print axioms infiniteSectionNormToInfinity_le_iff
#print axioms infiniteSectionNormFromInfinity_le_iff
#print axioms infiniteSectionNormInfinityInfinity_le_iff
#print axioms infiniteSectionNormToInfinity_finite_iff
#print axioms infiniteSectionNormFromInfinity_finite_iff
#print axioms infiniteSectionNormInfinityInfinity_finite_iff
end
end APSS
