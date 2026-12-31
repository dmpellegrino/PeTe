import APSS_PittGaussianCounterexampleDirect
import APSS_PittOperator
import APSS_PittOperatorInput
import Mathlib.Analysis.Normed.Operator.Compact.Basic
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem pitt_diag_row_sum_eval (d x : ℕ → ℝ) (i : ℕ) :
    (∑' j,pittDiagMatrix d i j*x j) = d i*x i := by
  rw [tsum_eq_single i]
  · simp [pittDiagMatrix]
  · intro j hj
    simp [pittDiagMatrix,Ne.symm hj]

/-- The deterministic example is genuinely a compact continuous linear map
between the actual Mathlib sequence spaces, not just uniformly bounded sections. -/
theorem pitt_diag_exists_compact_clm {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
      lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
      IsCompactOperator T ∧ ∀ x i, T x i = pittDiagWeight i*x i := by
  have hq : 1 ≤ q := hp.trans hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨T,hT,hform⟩ := infiniteMatrixBound_exists_clm _ hp hq (pittDiagWeight_pos 0).le
    (pitt_diag_actual_bound pittDiagWeight hp0 hpq (pittDiagWeight_pos 0).le
      (fun i=>by rw [abs_of_pos (pittDiagWeight_pos i)]; exact pittDiagWeight_anti (Nat.zero_le i)))
  have hform' (x) (i : ℕ) : T x i = pittDiagWeight i*x i := (hform x i).trans (pitt_diag_row_sum_eval pittDiagWeight x i)
  refine ⟨T,?_,hform'⟩
  let V := lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)
  let W := lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)
  have hclosed : IsClosed {S : V →L[ℝ] W | IsCompactOperator S} := isClosed_setOf_isCompactOperator
  apply hclosed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hε2 : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := pittDiagWeight_tail (ε/2) hε2
  let R (i : ℕ) : V →L[ℝ] W :=
    (ContinuousLinearMap.toSpanSingleton ℝ (lp.single (E := fun _ : ℕ => ℝ) (ENNReal.ofReal q) i (pittDiagWeight i))).comp
      (lp.evalCLM ℝ (fun _ : ℕ=>ℝ) (ENNReal.ofReal p) i)
  let S : V →L[ℝ] W := ∑ i ∈ Finset.range N, R i
  have hR (i : ℕ) : R i ∈ compactOperator (RingHom.id ℝ) V W := by
    change IsCompactOperator (R i)
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℝ (lp.single (E := fun _ : ℕ => ℝ) (ENNReal.ofReal q) i (pittDiagWeight i)))).comp_clm
      (lp.evalCLM ℝ (fun _ : ℕ=>ℝ) (ENNReal.ofReal p) i)
  have hS : IsCompactOperator S := (compactOperator (RingHom.id ℝ) V W).sum_mem (fun i _=>hR i)
  refine ⟨S,hS,?_⟩
  have hSform (x : V) (i : ℕ) : S x i = if i<N then pittDiagWeight i*x i else 0 := by
    change (∑ j ∈ Finset.range N,R j) x i = _
    rw [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply]
    have E (j : ℕ) : R j x i = if i=j then pittDiagWeight j*x j else 0 := by
      change (ContinuousLinearMap.toSpanSingleton ℝ (lp.single (E := fun _ : ℕ => ℝ) (ENNReal.ofReal q) j (pittDiagWeight j)) (x j)) i = _
      rw [ContinuousLinearMap.toSpanSingleton_apply,lp.coeFn_smul,Pi.smul_apply]
      by_cases hij : i=j
      · subst i; simp [lp.single_apply_self,mul_comm]
      · simp [lp.single_apply_ne _ _ _ hij,hij]
    simp_rw [E]
    rw [Finset.sum_ite_eq]
    simp
  let d : ℕ → ℝ := fun i=> if i<N then 0 else pittDiagWeight i
  have hd (i : ℕ) : |d i| ≤ ε/2 := by
    by_cases hi : i<N
    · simp [d,hi,hε2.le]
    · simpa [d,hi,abs_of_pos (pittDiagWeight_pos i)] using hN i (Nat.le_of_not_gt hi)
  obtain ⟨U,hU,hUform⟩ := infiniteMatrixBound_exists_clm _ hp hq hε2.le
    (pitt_diag_actual_bound d hp0 hpq hε2.le hd)
  have E : T-S=U := by
    ext x i
    change T x i - S x i = U x i
    rw [hform',hSform,hUform,pitt_diag_row_sum_eval]
    by_cases hi : i<N <;> simp [d,hi]
  rw [dist_eq_norm,E]
  exact hU.trans_lt (by linarith)

/-- For random diagonal weights, almost surely no continuous linear map of
the sequence spaces can have the claimed diagonal coordinate formula. -/
theorem pitt_diag_gaussian_no_clm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : ℕ → Ω → ℝ)
    (hg : ∀ n, Measurable (g n)) (hind : iIndepFun g μ)
    (hlaw : ∀ n, μ.map (g n) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    μ {ω | ¬ ∃ T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
      lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
      ∀ x i, T x i = pittDiagWeight i*g i ω*x i} = 1 := by
  apply le_antisymm
  · calc
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [←pitt_diag_gaussian_no_actual_bound μ g hg hind hlaw (by linarith : 0 < p) (by linarith : 0 < q)]
  apply measure_mono
  intro ω hω
  intro h
  obtain ⟨T,hT⟩ := h
  have H := clm_matrix_bound hp hq T
  have E : (fun i j => T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i) =
    pittDiagMatrix (fun i=>pittDiagWeight i*g i ω) := by
    funext i j
    rw [hT]
    by_cases h : i=j
    · subst j; simp [pittDiagMatrix,lp.single_apply_self]
    · simp [pittDiagMatrix,h,lp.single_apply_ne _ _ _ h]
  rw [E] at H
  exact hω ⟨‖T‖,norm_nonneg _,H⟩

#print axioms pitt_diag_exists_compact_clm
#print axioms pitt_diag_gaussian_no_clm
end
end APSS
