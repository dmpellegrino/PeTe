import APSS_GridIncrementFamily

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- An exponential envelope controls the absolute value, with both signs. -/
def gridExpEnvelope (t A : ℝ) (x : ℝ) : ℝ :=
  Real.exp (t*x-t*A) + Real.exp (-t*x-t*A)

theorem gridExpEnvelope_nonneg (t A x : ℝ) : 0 ≤ gridExpEnvelope t A x := by
  unfold gridExpEnvelope
  positivity

theorem gridExpEnvelope_pointwise {t A : ℝ} (ht : 1 ≤ t) (x : ℝ) :
    |x| ≤ A + gridExpEnvelope t A x := by
  have he : |x| ≤ A + Real.exp (t*|x|-t*A) := by
    by_cases h : |x| ≤ A
    · exact h.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hmul := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (le_of_not_ge h))
      have H := Real.add_one_le_exp (t*|x|-t*A)
      linarith
  refine he.trans (add_le_add_right ?_ _)
  unfold gridExpEnvelope
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem gridExpEnvelope_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {t C : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C)
    (hX : HasSubgaussianMGF X ⟨C/t,by positivity⟩ μ) :
    let A := C/2+5
    Integrable (fun x => gridExpEnvelope t A (X x)) μ ∧
      (∫ x, gridExpEnvelope t A (X x) ∂μ) ≤ 2*Real.exp (-5*t) := by
  intro A
  let f := fun s : ℝ => fun x : Ω => Real.exp (s*X x)
  have hf (s : ℝ) : Integrable (f s) μ := hX.integrable_exp_mul s
  have he : (fun x => gridExpEnvelope t A (X x)) =
      fun x => Real.exp (-t*A)*f t x + Real.exp (-t*A)*f (-t) x := by
    funext x
    unfold gridExpEnvelope f
    rw [show t*X x-t*A = -t*A+t*X x by ring,
      show -t*X x-t*A = -t*A+(-t)*X x by ring,Real.exp_add,Real.exp_add]
  rw [he]
  refine ⟨((hf t).const_mul _).add ((hf (-t)).const_mul _),?_⟩
  rw [integral_add ((hf t).const_mul _) ((hf (-t)).const_mul _),integral_const_mul,integral_const_mul]
  have hm (s : ℝ) : (∫ x, f s x ∂μ) ≤ Real.exp ((C/t)*s^2/2) := hX.mgf_le s
  have ht0 : t ≠ 0 := by linarith
  have hp : 0 ≤ Real.exp (-t*A) := (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (-t*A)*Real.exp ((C/t)*t^2/2) +
        Real.exp (-t*A)*Real.exp ((C/t)*(-t)^2/2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hm t) hp) (mul_le_mul_of_nonneg_left (hm (-t)) hp)
    _ = _ := by
      rw [← Real.exp_add,← Real.exp_add]
      have h1 : -t*A + C/t*t^2/2 = -5*t := by dsimp [A]; field_simp; ring
      have h2 : -t*A + C/t*(-t)^2/2 = -5*t := by dsimp [A]; field_simp; ring
      rw [h1,h2]
      ring

theorem gridLevelWeight_le (r : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    Real.exp (-2*((r:ℝ)+1)*L) ≤ rankWeight r := by
  apply le_trans _ (rank_weight r)
  apply Real.exp_le_exp.mpr
  have H := Real.log_le_sub_one_of_pos (show 0 < (r:ℝ)+2 by positivity)
  unfold rankLog
  have hmul := mul_le_mul_of_nonneg_left hL (show 0 ≤ (r:ℝ)+1 by positivity)
  linarith

/-- Common integrable envelope for all levels of finite families.
The number of tests at level r+1 is at most exp(3(r+1)L), and their
centered sub-Gaussian variance proxies are C/((r+1)L).
No independence among tests is needed. -/
theorem gridCommonEnvelope {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℕ}
    (S : Fin M → Finset ι) (X : Fin M → ι → Ω → ℝ)
    {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hcard : ∀ r, ((S r).card:ℝ) ≤ Real.exp (3*((r.val:ℝ)+1)*L))
    (hX : ∀ r, ∀ i ∈ S r,
      HasSubgaussianMGF (X r i) ⟨C/(((r.val:ℝ)+1)*L),by positivity⟩ μ) :
    ∃ W : Ω → ℝ, Integrable W μ ∧ (∀ x, 0 ≤ W x) ∧
      (∫ x, W x ∂μ) ≤ C/2+7 ∧ ∀ r i, i ∈ S r → ∀ x, |X r i x| ≤ W x := by
  let A := C/2+5
  let t : Fin M → ℝ := fun r => ((r.val:ℝ)+1)*L
  have ht (r : Fin M) : 1 ≤ t r := by
    dsimp [t]
    nlinarith [show 0 ≤ (r.val:ℝ) by positivity]
  let E : Fin M → ι → Ω → ℝ := fun r i x => gridExpEnvelope (t r) A (X r i x)
  have hE (r : Fin M) (i : ι) (hi : i ∈ S r) :
      Integrable (E r i) μ ∧ (∫ x, E r i x ∂μ) ≤ 2*Real.exp (-5*t r) :=
    gridExpEnvelope_integral (ht r) hC (hX r i hi)
  let W : Ω → ℝ := fun x => A + ∑ r, ∑ i ∈ S r, E r i x
  have hsum : Integrable (fun x => ∑ r, ∑ i ∈ S r, E r i x) μ :=
    integrable_finsetSum _ (fun r _ => integrable_finsetSum _ (fun i hi => (hE r i hi).1))
  have hen (r : Fin M) (i : ι) (x : Ω) : 0 ≤ E r i x := gridExpEnvelope_nonneg _ _ _
  refine ⟨W,(integrable_const _).add hsum,?_,?_,?_⟩
  · intro x
    exact add_nonneg (by dsimp [A]; positivity)
      (Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun i _ => hen r i x)))
  · dsimp only [W]
    rw [integral_add (integrable_const _) hsum,integral_const]
    simp only [probReal_univ,one_smul]
    rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun i hi => (hE r i hi).1))]
    have hb (r : Fin M) : (∫ x, ∑ i ∈ S r, E r i x ∂μ) ≤ 2*rankWeight r.val := by
      rw [integral_finsetSum _ (fun i hi => (hE r i hi).1)]
      calc
        _ ≤ ∑ i ∈ S r, 2*Real.exp (-5*t r) := Finset.sum_le_sum (fun i hi => (hE r i hi).2)
        _ = ((S r).card:ℝ)*(2*Real.exp (-5*t r)) := by simp
        _ ≤ Real.exp (3*t r)*(2*Real.exp (-5*t r)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa [t,mul_assoc] using hcard r
        _ = 2*Real.exp (-2*t r) := by
          rw [show Real.exp (3*t r)*(2*Real.exp (-5*t r)) =
            2*(Real.exp (3*t r)*Real.exp (-5*t r)) by ring,← Real.exp_add]
          congr 2
          ring
        _ ≤ 2*rankWeight r.val := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          simpa [t,mul_assoc] using gridLevelWeight_le r.val hL
    have htot : (∑ r : Fin M, ∫ x, ∑ i ∈ S r, E r i x ∂μ) ≤ 2 := by
      calc
        _ ≤ ∑ r : Fin M, 2*rankWeight r.val := Finset.sum_le_sum (fun r _ => hb r)
        _ = 2*(∑ r : Fin M, rankWeight r.val) := by rw [Finset.mul_sum]
        _ ≤ 2 := by linarith [rank_total M]
    dsimp [A]
    linarith
  · intro r i hi x
    apply (gridExpEnvelope_pointwise (A := A) (ht r) (X r i x)).trans
    change A + E r i x ≤ A + ∑ s, ∑ j ∈ S s, E s j x
    apply add_le_add_right
    exact (Finset.single_le_sum (fun j _ => hen r j x) hi).trans
      (Finset.single_le_sum (fun s _ => Finset.sum_nonneg (fun j _ => hen s j x)) (Finset.mem_univ r))

#print axioms gridExpEnvelope_nonneg
#print axioms gridExpEnvelope_pointwise
#print axioms gridExpEnvelope_integral
#print axioms gridLevelWeight_le
#print axioms gridCommonEnvelope
end
end APSS
