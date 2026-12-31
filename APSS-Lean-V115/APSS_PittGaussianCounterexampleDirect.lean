import APSS_PittGaussianDiagonalFinite
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.PSeries
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- A positive absolute constant in a simple Gaussian lower-tail estimate. -/
def pittGaussianTailConstant : ℝ := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-1)

theorem pittGaussianTailConstant_pos : 0 < pittGaussianTailConstant := by
  unfold pittGaussianTailConstant
  positivity [Real.pi_pos]

/-- A direct lower bound obtained by integrating the Gaussian density
over [t,t+1]. No normal tail asymptotics are needed. -/
theorem pitt_gaussian_tail_absolute_lower {t : ℝ} (ht : 0 ≤ t) :
    pittGaussianTailConstant*Real.exp (-t^2) ≤
      (gaussianReal 0 1).real {x:ℝ | t ≤ |x|} := by
  let c := pittGaussianTailConstant*Real.exp (-t^2)
  have hc : 0 ≤ c := (mul_pos pittGaussianTailConstant_pos (Real.exp_pos _)).le
  let S := Set.Icc t (t+1)
  have hSm : MeasurableSet S := measurableSet_Icc
  have hvol : volume S = 1 := by
    dsimp [S]
    rw [Real.volume_Icc,show t+1-t=1 by ring,ENNReal.ofReal_one]
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,hvol]; norm_num⟩
  have hdom (x : ℝ) (hx : x ∈ S) : c ≤ gaussianPDFReal 0 1 x := by
    have hx0 : 0 ≤ x := ht.trans hx.1
    have hsq : x^2 ≤ (t+1)^2 := pow_le_pow_left₀ hx0 hx.2 2
    unfold c pittGaussianTailConstant gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero]
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity [Real.pi_pos])
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (t-1)]
  have hInt := integral_mono_ae (integrable_const c)
    (integrable_gaussianPDFReal 0 1).restrict (by filter_upwards [ae_restrict_mem hSm] with x hx using hdom x hx)
  have hCint : (∫ _x in S, c) = c := by
    rw [integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,hvol]
    simp
  rw [hCint] at hInt
  have H : c ≤ (gaussianReal 0 1).real S := by
    rw [measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal (hc.trans hInt)]
    exact hInt
  exact H.trans (measureReal_mono (fun x hx=>show t ≤ |x| from hx.1.trans (le_abs_self x)))

/-- Almost sure blow-up of the Gaussian diagonal, using only diagonal independence. -/
theorem pitt_diag_gaussian_entry_unbounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : ℕ → Ω → ℝ)
    (hg : ∀ n, Measurable (g n)) (hind : iIndepFun g μ)
    (hlaw : ∀ n, μ.map (g n) = gaussianReal 0 1) :
    μ {ω | (⨆ n : ℕ, ENNReal.ofReal |pittDiagWeight n * g n ω|) = ⊤} = 1 := by
  let t (n : ℕ) := Real.sqrt (Real.log ((n:ℝ)+2))
  let B (n : ℕ) : Set ℝ := {x | t n ≤ |x|}
  let S (n : ℕ) := g n ⁻¹' B n
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_le measurable_const continuous_abs.measurable
  have hS (n : ℕ) : MeasurableSet (S n) := hg n (hB n)
  have hI : iIndepSet S μ := by
    apply (iIndepSet_iff_meas_biInter hS).mpr
    intro F
    exact hind.meas_biInter (fun i _ => ⟨B i,hB i,rfl⟩)
  have htail (n : ℕ) : pittGaussianTailConstant / ((n:ℝ)+2) ≤ (μ (S n)).toReal := by
    have H := pitt_gaussian_tail_absolute_lower (Real.sqrt_nonneg (Real.log ((n:ℝ)+2)))
    have E : Real.exp (-(t n)^2) = (((n:ℝ)+2))⁻¹ := by
      dsimp [t]
      rw [Real.sq_sqrt (Real.log_nonneg (by have : (0:ℝ)≤n := Nat.cast_nonneg _; linarith)),Real.exp_neg,Real.exp_log (by positivity)]
    change pittGaussianTailConstant * Real.exp (-(t n)^2) ≤ (gaussianReal 0 1).real (B n) at H
    rw [E,←div_eq_mul_inv] at H
    have hmap : μ (S n) = gaussianReal 0 1 (B n) := by
      rw [← hlaw n,Measure.map_apply (hg n) (hB n)]
    rw [hmap]
    exact H
  have hdiv : ¬Summable (fun n : ℕ => pittGaussianTailConstant / ((n:ℝ)+2)) := by
    intro hs
    have hs' := hs.mul_left pittGaussianTailConstant⁻¹
    have H : Summable (fun n : ℕ => ((n:ℝ)+2)⁻¹) := by
      have E (n : ℕ) : pittGaussianTailConstant⁻¹ * (pittGaussianTailConstant / ((n:ℝ)+2)) = ((n:ℝ)+2)⁻¹ := by
        field_simp [pittGaussianTailConstant_pos.ne']
      simpa only [E] using hs'
    apply Real.not_summable_natCast_inv
    apply (summable_nat_add_iff 2).mp
    simpa only [Nat.cast_add,Nat.cast_ofNat] using H
  have hsum : (∑' n, μ (S n)) = ⊤ := by
    by_contra h
    have H := (ENNReal.hasSum_toReal h).summable
    apply hdiv
    exact Summable.of_nonneg_of_le (fun n=>by positivity [pittGaussianTailConstant_pos]) htail H
  have hBC := measure_limsup_eq_one hS hI hsum
  have hsub : Filter.limsup S atTop ⊆ {ω | (⨆ n : ℕ, ENNReal.ofReal |pittDiagWeight n * g n ω|) = ⊤} := by
    intro ω hω
    have hf := (mem_limsup_iff_frequently_mem.mp hω)
    change (⨆ n : ℕ, ENNReal.ofReal |pittDiagWeight n * g n ω|) = ⊤
    by_contra! hfin
    let D := (⨆ n : ℕ, ENNReal.ofReal |pittDiagWeight n * g n ω|).toReal
    obtain ⟨k,hk⟩ := pittDiagRoot_unbounded D
    obtain ⟨n,hkn,hn⟩ := frequently_atTop.mp hf k
    have hn' : t n ≤ |g n ω| := hn
    have hroot : pittDiagRoot n ≤ |pittDiagWeight n*g n ω| := by
      rw [abs_mul,abs_of_pos (pittDiagWeight_pos n)]
      have H := mul_le_mul_of_nonneg_left hn' (pittDiagWeight_pos n).le
      have E : pittDiagWeight n*t n = pittDiagRoot n := by
        rw [show t n = pittDiagRoot n^2 from (pittDiagRoot_sq n).symm,pittDiagWeight]
        field_simp [(pittDiagRoot_pos n).ne']
      rwa [E] at H
    have hu : ENNReal.ofReal |pittDiagWeight n*g n ω| ≤ ⨆ j : ℕ, ENNReal.ofReal |pittDiagWeight j*g j ω| := le_iSup (fun j : ℕ => ENNReal.ofReal |pittDiagWeight j*g j ω|) n
    have hu' := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hu
    exact (not_lt_of_ge (hroot.trans hu')) (hk.trans_le (pittDiagRoot_mono hkn))
  apply le_antisymm
  · calc
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [←hBC]
  exact measure_mono hsub

#print axioms pitt_diag_gaussian_entry_unbounded

/-- An entry is controlled by the finite-section norm, by testing a coordinate vector. -/
theorem pitt_diag_entry_le_finiteOperator {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (i : Fin m) (j : Fin n) :
    |M i j| ≤ matrixOperator p q M := by
  classical
  let x : Fin n → ℝ := fun k=>if k=j then 1 else 0
  have hx : ∑ k, |x k|^p = 1 := by simp [x,Real.zero_rpow hp.ne',apply_ite]
  have H := matrixOperator_global hp hq M x
  have E (k : Fin m) : ∑ l,M k l*x l=M k j := by simp [x,mul_ite]
  simp_rw [E,hx,Real.one_rpow,mul_one] at H
  have hsingle : |M i j|^q ≤ ∑ k, |M k j|^q :=
    Finset.single_le_sum (f := fun k=> |M k j|^q) (fun k _=>by positivity) (Finset.mem_univ i)
  have HH := Real.rpow_le_rpow (by positivity) (hsingle.trans H) (by positivity : 0 ≤ 1/q)
  rw [←Real.rpow_mul (abs_nonneg _),←Real.rpow_mul (matrixOperator_nonneg hp hq M),
    mul_one_div_cancel hq.ne',Real.rpow_one,Real.rpow_one] at HH
  exact HH

theorem pitt_diag_entry_le_infiniteOperator (M : ℕ → ℕ → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    ENNReal.ofReal |M n n| ≤ infiniteSectionNorm M p q := by
  let A : Fin (n+1) → Fin (n+1) → ℝ := fun i j=>M i j
  let i : Fin (n+1) := ⟨n,by omega⟩
  exact (ENNReal.ofReal_le_ofReal (pitt_diag_entry_le_finiteOperator A hp hq i i)).trans
    (le_iSup (fun N : ℕ=>ENNReal.ofReal (matrixOperator p q (fun (i j : Fin N)=>M i j))) (n+1))

/-- For all finite positive exponents the Gaussian diagonal has infinite norm a.s. -/
theorem pitt_diag_gaussian_operator_unbounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : ℕ → Ω → ℝ)
    (hg : ∀ n, Measurable (g n)) (hind : iIndepFun g μ)
    (hlaw : ∀ n, μ.map (g n) = gaussianReal 0 1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    μ {ω | infiniteSectionNorm (pittDiagMatrix (fun n=>pittDiagWeight n*g n ω)) p q = ⊤} = 1 := by
  apply le_antisymm
  · calc
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [←pitt_diag_gaussian_entry_unbounded μ g hg hind hlaw]
  apply measure_mono
  intro ω hω
  change (⨆ n : ℕ, ENNReal.ofReal |pittDiagWeight n*g n ω|) = ⊤ at hω
  change infiniteSectionNorm (pittDiagMatrix (fun n=>pittDiagWeight n*g n ω)) p q = ⊤
  apply top_unique
  rw [← hω]
  apply iSup_le
  intro n
  simpa [pittDiagMatrix] using pitt_diag_entry_le_infiniteOperator (pittDiagMatrix (fun n=>pittDiagWeight n*g n ω)) hp hq n

/-- Actual matrix boundedness fails almost surely, with no finite norm bound. -/
theorem pitt_diag_gaussian_no_actual_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : ℕ → Ω → ℝ)
    (hg : ∀ n, Measurable (g n)) (hind : iIndepFun g μ)
    (hlaw : ∀ n, μ.map (g n) = gaussianReal 0 1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    μ {ω | ¬ ∃ C : ℝ, 0 ≤ C ∧ infiniteMatrixBound
      (pittDiagMatrix (fun n=>pittDiagWeight n*g n ω)) p q C} = 1 := by
  have E : {ω | ¬ ∃ C : ℝ, 0 ≤ C ∧ infiniteMatrixBound
      (pittDiagMatrix (fun n=>pittDiagWeight n*g n ω)) p q C} =
      {ω | infiniteSectionNorm (pittDiagMatrix (fun n=>pittDiagWeight n*g n ω)) p q = ⊤} := by
    ext ω
    simp only [Set.mem_setOf_eq, ←infiniteSectionNorm_finite_iff _ hp hq, not_lt, top_le_iff]
  rw [E]
  exact pitt_diag_gaussian_operator_unbounded μ g hg hind hlaw hp hq

#print axioms pitt_diag_entry_le_infiniteOperator
#print axioms pitt_diag_gaussian_operator_unbounded
#print axioms pitt_diag_gaussian_no_actual_bound

end
end APSS
