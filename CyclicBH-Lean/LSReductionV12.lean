import CyclicBH_V11
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace CyclicBH
open Finset Set Filter
open scoped Topology

private theorem squareLog_hasDeriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^2 * Real.log (t^2))
      (4 * (x * Real.log x) + 2*x) x := by
  by_cases hx : x = 0
  · subst x
    simp only [zero_mul, mul_zero, add_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, smul_eq_mul]
    have h : Tendsto (fun x : ℝ => 2*(x*Real.log x)) (𝓝[≠] 0) (𝓝 0) := by
      have hc := ((continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul Real.continuous_mul_log).continuousAt (x := (0:ℝ))
      have hc' : ContinuousAt (fun x : ℝ => 2*(x*Real.log x)) 0 := hc
      simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    rw [Real.log_pow]
    field_simp
    ring
  · have hsq : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa [Finset.sum_range_succ, two_mul] using (hasDerivAt_id x).fun_pow' 2
    have h := (Real.hasDerivAt_mul_log (pow_ne_zero 2 hx)).comp (h := fun t : ℝ => t^2) x hsq
    convert! h using 1
    rw [Real.log_pow]
    ring

private theorem squareLog_hasStrictDeriv (x : ℝ) :
    HasStrictDerivAt (fun t : ℝ => t^2*Real.log (t^2))
      (4*(x*Real.log x)+2*x) x :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall squareLog_hasDeriv)
    ((continuous_const.mul Real.continuous_mul_log).add
      (continuous_const.mul continuous_id)).continuousAt

noncomputable def lsSphereObjective {ι : Type*} [Fintype ι]
    (D : ℝ) (g : ι → ℝ) : ℝ :=
  (∑ i, (g i)^2 * Real.log ((g i)^2)) + D*(∑ i, g i)^2

noncomputable def lsSphereConstraint {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ :=
  ∑ i, (g i)^2

private theorem lsSphereConstraint_continuous {ι : Type*} [Fintype ι] :
    Continuous (lsSphereConstraint : (ι → ℝ) → ℝ) := by
  unfold lsSphereConstraint
  fun_prop

private theorem lsSphereObjective_continuous {ι : Type*} [Fintype ι] (D : ℝ) :
    Continuous (lsSphereObjective D : (ι → ℝ) → ℝ) := by
  unfold lsSphereObjective
  apply Continuous.add
  · apply continuous_finsetSum
    intro i hi
    exact Real.continuous_mul_log.comp ((continuous_apply i).pow 2)
  · fun_prop

private theorem lsSphere_compact {ι : Type*} [Fintype ι] :
    IsCompact {g : ι → ℝ | lsSphereConstraint g = 1} := by
  have hc : IsCompact (Set.univ.pi (fun _ : ι => Icc (-1:ℝ) 1)) :=
    isCompact_univ_pi (fun i => isCompact_Icc)
  apply hc.of_isClosed_subset
  · exact isClosed_singleton.preimage lsSphereConstraint_continuous
  · intro g hg i hi
    have h : (g i)^2 ≤ 1 := calc
      _ ≤ ∑ j, (g j)^2 := single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
      _ = 1 := hg
    exact ⟨by nlinarith, by nlinarith⟩

private theorem lsSphereObjective_abs {ι : Type*} [Fintype ι] (D : ℝ) (hD : 0 ≤ D)
    (g : ι → ℝ) : lsSphereObjective D g ≤ lsSphereObjective D (fun i => |g i|) := by
  unfold lsSphereObjective
  simp only [sq_abs]
  have h := Finset.abs_sum_le_sum_abs (s := (univ : Finset ι)) (f := g)
  have hb : 0 ≤ ∑ i, |g i| := sum_nonneg (fun i _ => abs_nonneg _)
  have hs : (∑ i, g i)^2 ≤ (∑ i, |g i|)^2 := by
    rw [← sq_abs (∑ i, g i)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs hD) _

private theorem lsSphere_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ g : ι → ℝ, lsSphereConstraint g = 1 ∧ (∀ i, 0 ≤ g i) ∧
      IsMaxOn (lsSphereObjective D) {g | lsSphereConstraint g = 1} g := by
  classical
  let i : ι := Classical.choice inferInstance
  have hne : ({g : ι → ℝ | lsSphereConstraint g = 1} : Set (ι → ℝ)).Nonempty := by
    refine ⟨Pi.single i 1, ?_⟩
    simp [lsSphereConstraint, Pi.single_apply]
  obtain ⟨g, hg, hm⟩ := lsSphere_compact.exists_isMaxOn hne
    (lsSphereObjective_continuous D).continuousOn
  refine ⟨fun i => |g i|, ?_, fun i => abs_nonneg _, ?_⟩
  · simpa [lsSphereConstraint, sq_abs] using hg
  · intro x hx
    exact (hm hx).trans (lsSphereObjective_abs D hD g)

/-- At any nonnegative maximizer of the homogeneous log-Sobolev objective on the
unit sphere, the coordinate stationarity equation is one strictly convex equation. -/
theorem lsSphere_stationary {ι : Type*} [Fintype ι] (D : ℝ)
    (g : ι → ℝ) (hg : lsSphereConstraint g = 1)
    (hm : IsMaxOn (lsSphereObjective D) {g | lsSphereConstraint g = 1} g) :
    ∃ A B : ℝ, ∀ i, 4*(g i * Real.log (g i)) + A*g i = B := by
  classical
  let P (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hf : HasStrictFDerivAt lsSphereConstraint
      (∑ i, (2*g i) • P i) g := by
    unfold lsSphereConstraint
    apply HasStrictFDerivAt.fun_sum
    intro i hi
    have h := ((P i).hasStrictFDerivAt (x := g)).pow 2
    have he : (2*g i) • P i = (2 • (P i) g ^ (2-1)) • P i := by
      ext x
      simp [P]
    rw [he]
    exact h
  have hsum : HasStrictFDerivAt (fun x : ι → ℝ => ∑ i, x i) (∑ i, P i) g := by
    apply HasStrictFDerivAt.fun_sum
    intro i hi
    exact (P i).hasStrictFDerivAt
  have hlog : HasStrictFDerivAt (fun x : ι → ℝ => ∑ i, (x i)^2 * Real.log ((x i)^2))
        (∑ i, (4*(g i*Real.log (g i))+2*g i) • P i) g := by
    apply HasStrictFDerivAt.fun_sum
    intro i hi
    exact (squareLog_hasStrictDeriv (g i)).comp_hasStrictFDerivAt g (P i).hasStrictFDerivAt
  have hp : HasStrictFDerivAt (lsSphereObjective D)
      ((∑ i, (4*(g i*Real.log (g i))+2*g i) • P i) +
        (D*(2*∑ i, g i)) • (∑ i, P i)) g := by
    unfold lsSphereObjective
    have h := hlog.add ((hsum.pow 2).const_mul D)
    convert! h using 1
    ext x
    simp
    ring
  have hl : IsLocalExtrOn (lsSphereObjective D)
      {x | lsSphereConstraint x = lsSphereConstraint g} g := by
    rw [hg]
    exact Or.inr (Filter.mem_of_superset self_mem_nhdsWithin hm)
  obtain ⟨a,b,hab,H⟩ := hl.exists_multipliers_of_hasStrictFDerivAt_1d hf hp
  have H' (i : ι) : a*(2*g i) + b*(4*(g i*Real.log (g i))+2*g i + D*(2*∑ j, g j)) = 0 := by
    have h := DFunLike.congr_fun H (Pi.single i 1)
    simp [P, Pi.single_apply, Finset.sum_ite_eq'] at h
    linarith [h, mul_add b (4*(g i*Real.log (g i))+2*g i) (D*(2*∑ j, g j))]
  have hb : b ≠ 0 := by
    intro hz
    have ha : a ≠ 0 := by
      intro ha
      exact hab (by simp [ha,hz])
    have hzero (i : ι) : g i = 0 := by
      have h := H' i
      simp [hz, ha] at h
      exact h
    simp [lsSphereConstraint, hzero] at hg
  refine ⟨2 + 2*a/b, -(D*(2*∑ j, g j)), fun i => ?_⟩
  apply (mul_left_cancel₀ hb)
  have h := H' i
  field_simp [hb]
  nlinarith [h]


private theorem strictConvex_no_three_roots (A B a b c : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbc : b < c)
    (hfa : 4*(a*Real.log a)+A*a = B)
    (hfb : 4*(b*Real.log b)+A*b = B)
    (hfc : 4*(c*Real.log c)+A*c = B) : False := by
  let r := (c-b)/(c-a)
  let s := (b-a)/(c-a)
  have hca : 0 < c-a := by linarith
  have hr : 0 < r := div_pos (by linarith) hca
  have hs : 0 < s := div_pos (by linarith) hca
  have hrs : r+s = 1 := by dsimp [r,s]; field_simp; ring
  have hmid : r*a+s*c = b := by dsimp [r,s]; field_simp; ring
  have h := Real.strictConvexOn_mul_log.2 (show a ∈ Ici (0:ℝ) from ha)
    (show c ∈ Ici (0:ℝ) from by change 0 ≤ c; linarith) (show a ≠ c from by linarith) hr hs hrs
  simp only [smul_eq_mul, hmid] at h
  have h1 := congrArg (r * ·) hfa
  have h2 := congrArg (s * ·) hfc
  have h3 := congrArg (B * ·) hrs
  have h4 := congrArg (A * ·) hmid
  nlinarith only [h,h1,h2,h3,h4,hfb]

/-- A maximizer of the finite uniform log-Sobolev objective has at most two
different coordinate values. No assumptions about the scalar inequality are used. -/
theorem lsSphere_two_values {ι : Type*} [Fintype ι] [Nonempty ι] (D : ℝ) (hD : 0 ≤ D) :
    ∃ (g : ι → ℝ) (a b : ℝ), lsSphereConstraint g = 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧
      (∀ i, g i = a ∨ g i = b) ∧
      IsMaxOn (lsSphereObjective D) {g | lsSphereConstraint g = 1} g := by
  classical
  obtain ⟨g,hg,hn,hm⟩ := lsSphere_max (ι := ι) D hD
  obtain ⟨A,B,hroot⟩ := lsSphere_stationary D g hg hm
  let V : Finset ℝ := univ.image g
  have hV : V.Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact ⟨g i, mem_image_of_mem g (mem_univ i)⟩
  let a := V.min' hV
  let b := V.max' hV
  obtain ⟨ia,_,hia⟩ := mem_image.mp (V.min'_mem hV)
  obtain ⟨ib,_,hib⟩ := mem_image.mp (V.max'_mem hV)
  change g ia = a at hia
  change g ib = b at hib
  refine ⟨g,a,b,hg,hia ▸ hn ia,hib ▸ hn ib,?_,hm⟩
  intro i
  have hi : g i ∈ V := mem_image_of_mem g (mem_univ i)
  have h1 : a ≤ g i := V.min'_le _ hi
  have h2 : g i ≤ b := V.le_max' _ hi
  by_contra! hne
  exact strictConvex_no_three_roots A B a (g i) b (hia ▸ hn ia)
    (lt_of_le_of_ne h1 (Ne.symm hne.1)) (lt_of_le_of_ne h2 hne.2)
    (hia ▸ hroot ia) (hroot i) (hib ▸ hroot ib)

end CyclicBH
#print axioms CyclicBH.lsSphere_stationary
#print axioms CyclicBH.lsSphere_two_values
