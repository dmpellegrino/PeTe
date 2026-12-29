/- Direct sum amplification used for left multiplication in Lemma 6.1.
   Arbitrary index set, with the Hilbert direct sum represented by lp 2. -/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic
open scoped BigOperators InnerProductSpace
namespace QuditAmplification
noncomputable section
variable {ι H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
abbrev Sum2 (ι H : Type*) [NormedAddCommGroup H] := lp (fun _ : ι => H) 2

theorem squared_sum_le (T : H →L[ℂ] K) (f : Sum2 ι H) (s : Finset ι) :
    ∑ i ∈ s, ‖T (f i)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, ‖T‖ ^ 2 * ‖f i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_pow]
      gcongr
      exact T.le_opNorm _
    _ = ‖T‖^2 * ∑ i ∈ s, ‖f i‖^2 := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ENNReal).toReal) f s

def ampFun (T : H →L[ℂ] K) (f : Sum2 ι H) : Sum2 ι K :=
  ⟨fun i => T (f i), memℓp_gen' (C := ‖T‖^2 * ‖f‖^2) (by
    intro s
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using squared_sum_le T f s)⟩

@[simp] theorem ampFun_apply (T : H →L[ℂ] K) (f : Sum2 ι H) (i : ι) :
    ampFun T f i = T (f i) := rfl

theorem ampFun_norm_le (T : H →L[ℂ] K) (f : Sum2 ι H) :
    ‖ampFun T f‖ ≤ ‖T‖ * ‖f‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ENNReal).toReal) (by positivity)
  intro s
  simp only [ampFun_apply, ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
  exact squared_sum_le T f s

def ampLinear (T : H →L[ℂ] K) : Sum2 ι H →ₗ[ℂ] Sum2 ι K where
  toFun := ampFun T
  map_add' f g := by ext i; simp [ampFun_apply, lp.coeFn_add]
  map_smul' c f := by ext i; simp [ampFun_apply, lp.coeFn_smul]

def amp (T : H →L[ℂ] K) : Sum2 ι H →L[ℂ] Sum2 ι K :=
  (ampLinear T).mkContinuous ‖T‖ (ampFun_norm_le T)

@[simp] theorem amp_apply (T : H →L[ℂ] K) (f : Sum2 ι H) (i : ι) :
    amp T f i = T (f i) := rfl

theorem amp_norm_le (T : H →L[ℂ] K) :
    ‖(amp T : Sum2 ι H →L[ℂ] Sum2 ι K)‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (ampFun_norm_le T)

theorem amp_single [DecidableEq ι] (T : H →L[ℂ] K) (i : ι) (x : H) :
    amp T (lp.single 2 i x : Sum2 ι H) = lp.single 2 i (T x) := by
  ext j
  by_cases h : j = i
  · subst j; simp [lp.single_apply]
  · simp [lp.single_apply, h]

theorem amp_norm_eq [Nonempty ι] (T : H →L[ℂ] K) :
    ‖(amp T : Sum2 ι H →L[ℂ] Sum2 ι K)‖ = ‖T‖ := by
  classical
  apply le_antisymm (amp_norm_le T)
  apply T.opNorm_le_bound (norm_nonneg _)
  intro x
  let i : ι := Classical.choice inferInstance
  have h := (amp T : Sum2 ι H →L[ℂ] Sum2 ι K).le_opNorm (lp.single 2 i x)
  rw [amp_single, lp.norm_single (by norm_num : (0 : ENNReal) < 2),
    lp.norm_single (by norm_num : (0 : ENNReal) < 2)] at h
  exact h

end
end QuditAmplification
#print axioms QuditAmplification.squared_sum_le
#print axioms QuditAmplification.amp_norm_eq
namespace QuditAmplification
noncomputable section
variable {ι κ H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem summable_sq (f : Sum2 ι H) : Summable (fun i => ‖f i‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)

theorem norm_sq_tsum (f : Sum2 ι H) : ‖f‖^2 = ∑' i, ‖f i‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f

def row (f : Sum2 (ι × κ) H) (i : ι) : Sum2 κ H :=
  ⟨fun j => f (i,j), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (summable_sq f).prod_factor i)⟩

@[simp] theorem row_apply (f : Sum2 (ι × κ) H) (i : ι) (j : κ) :
    row f i j = f (i,j) := rfl

def rows (f : Sum2 (ι × κ) H) : Sum2 ι (Sum2 κ H) :=
  ⟨row f, memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_tsum, row_apply]
    exact (summable_sq f).prod)⟩

@[simp] theorem rows_apply (f : Sum2 (ι × κ) H) (i : ι) (j : κ) :
    rows f i j = f (i,j) := rfl

def flatten (g : Sum2 ι (Sum2 κ H)) : Sum2 (ι × κ) H :=
  ⟨fun ij => g ij.1 ij.2, memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun i => summable_sq (g i), by simpa only [← norm_sq_tsum] using summable_sq g⟩)⟩

@[simp] theorem flatten_apply (g : Sum2 ι (Sum2 κ H)) (i : ι) (j : κ) :
    flatten g (i,j) = g i j := rfl

def fubini : Sum2 (ι × κ) H ≃ₗᵢ[ℂ] Sum2 ι (Sum2 κ H) :=
  { toFun := rows
    invFun := flatten
    left_inv := by intro f; ext ⟨i,j⟩; rfl
    right_inv := by intro g; ext i j; rfl
    map_add' := by intro f g; ext i j; rfl
    map_smul' := by intro c f; ext i j; rfl
    norm_map' := by
      intro f
      have h : ‖rows f‖^2 = ‖f‖^2 := by
        rw [norm_sq_tsum, norm_sq_tsum]
        simp_rw [norm_sq_tsum, rows_apply]
        exact (summable_sq f).tsum_prod.symm
      change ‖rows f‖ = ‖f‖
      nlinarith [norm_nonneg (rows f), norm_nonneg f] }

@[simp] theorem fubini_apply (f : Sum2 (ι × κ) H) (i : ι) (j : κ) :
    fubini f i j = f (i,j) := rfl

@[simp] theorem fubini_symm_apply (g : Sum2 ι (Sum2 κ H)) (i : ι) (j : κ) :
    fubini.symm g (i,j) = g i j := rfl
end
end QuditAmplification
#print axioms QuditAmplification.fubini
namespace QuditAmplification
noncomputable section
variable {ι κ κ' H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
def flatAmp (T : Sum2 κ H →L[ℂ] Sum2 κ' K) :
    Sum2 (ι × κ) H →L[ℂ] Sum2 (ι × κ') K :=
  (fubini.symm : Sum2 ι (Sum2 κ' K) ≃ₗᵢ[ℂ] Sum2 (ι × κ') K).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((amp T).comp (fubini : Sum2 (ι × κ) H ≃ₗᵢ[ℂ] Sum2 ι (Sum2 κ H)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem flatAmp_apply (T : Sum2 κ H →L[ℂ] Sum2 κ' K) (f : Sum2 (ι × κ) H) (i : ι) (j : κ') :
    flatAmp T f (i,j) = T (row f i) j := rfl

theorem flatAmp_norm_eq [Nonempty ι] (T : Sum2 κ H →L[ℂ] Sum2 κ' K) :
    ‖(flatAmp T : Sum2 (ι × κ) H →L[ℂ] Sum2 (ι × κ') K)‖ = ‖T‖ := by
  have ha : ‖(amp T : Sum2 ι (Sum2 κ H) →L[ℂ] Sum2 ι (Sum2 κ' K))‖ = ‖T‖ := amp_norm_eq T
  rw [← ha]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖fubini.symm (amp T (fubini x))‖ ≤ ‖(amp T : Sum2 ι (Sum2 κ H) →L[ℂ] Sum2 ι (Sum2 κ' K))‖ * ‖x‖
    rw [LinearIsometryEquiv.norm_map, ← (fubini : Sum2 (ι × κ) H ≃ₗᵢ[ℂ] Sum2 ι (Sum2 κ H)).norm_map x]
    exact (amp T).le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have h := (flatAmp T : Sum2 (ι × κ) H →L[ℂ] Sum2 (ι × κ') K).le_opNorm (fubini.symm y)
    change ‖fubini.symm (amp T (fubini (fubini.symm y)))‖ ≤ _ at h
    simpa only [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.apply_symm_apply] using h

theorem fubini_single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (x : H) :
    fubini (lp.single 2 (i,j) x : Sum2 (ι × κ) H) = lp.single 2 i (lp.single 2 j x) := by
  ext a b
  rw [fubini_apply]
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp_all [lp.single_apply, Prod.ext_iff]
end
end QuditAmplification
#print axioms QuditAmplification.flatAmp_norm_eq
#print axioms QuditAmplification.fubini_single
