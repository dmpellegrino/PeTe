/- Additional verified modules for Qudit_BH_Exponent_V10, Lemma 5.1.
   Lean 4.19.0, Mathlib v4.19.0. -/
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Tactic

open scoped BigOperators InnerProductSpace
open Set
namespace QuditLemma51
set_option maxHeartbeats 1500000

theorem one_sub_cos_le_of_nonneg (u : ℝ) (hu : 0 ≤ u) :
    1 - Real.cos u ≤ u := by
  by_cases h : u ≤ 2
  · have hm := mul_nonneg hu (sub_nonneg.mpr h)
    have hc := Real.one_sub_sq_div_two_le_cos (x := u)
    nlinarith
  · linarith [Real.neg_one_le_cos u]

theorem sine_error_nonneg (u : ℝ) (hu : 0 ≤ u) : u - Real.sin u ≤ u^2 / 2 := by
  let f := fun x : ℝ => x^2 / 2 - x + Real.sin x
  have hder (x : ℝ) : HasDerivAt f (x - 1 + Real.cos x) x := by
    have h := (((hasDerivAt_id x).pow 2).div_const 2).sub (hasDerivAt_id x) |>.add (Real.hasDerivAt_sin x)
    convert h using 1
    simp
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hder x).continuousAt.continuousWithinAt
    · exact fun x hx => (hder x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hder x).deriv]
      rw [interior_Ici] at hx
      have := one_sub_cos_le_of_nonneg x (le_of_lt hx)
      linarith
  have h := hm (show 0 ∈ Ici (0 : ℝ) by simp) (show u ∈ Ici (0 : ℝ) by simpa using hu) hu
  dsimp [f] at h
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, Real.sin_zero, add_zero] at h
  linarith

theorem sine_error (u : ℝ) : |u - Real.sin u| ≤ u^2 / 2 := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hu))]
    exact sine_error_nonneg u hu
  · have h := sine_error_nonneg (-u) (by linarith)
    rw [Real.sin_neg, neg_sq] at h
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.le_sin (by linarith)))]
    linarith

theorem scaled_sine_error (L h : ℝ) (hL : 0 < L) :
    |h - L * Real.sin (h/L)| ≤ h^2/(2*L) := by
  have h0 := sine_error (h/L)
  have h1 := mul_le_mul_of_nonneg_left h0 hL.le
  calc
    |h-L*Real.sin (h/L)| = L * |h/L - Real.sin (h/L)| := by
      rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
      congr 1
      field_simp
    _ ≤ L*((h/L)^2/2) := h1
    _ = h^2/(2*L) := by field_simp; ring

theorem scaled_sine_sq (L h : ℝ) (hL : 0 < L) :
    (h - L * Real.sin (h/L))^2 ≤ h^4/(4*L^2) := by
  have h0 := scaled_sine_error L h hL
  have hp : 0 ≤ h^2 / (2*L) := by positivity
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  rw [sq_abs] at h1
  calc
    (h-L*Real.sin (h/L))^2 ≤ (h^2/(2*L))^2 := h1
    _ = h^4/(4*L^2) := by ring

section FunctionalCalculus
variable {A : Type*} [NormedRing A] [StarRing A] [PartialOrder A]
  [StarOrderedRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]

/-- Exactly the operator order estimate preceding (5.4): the two continuous
functional-calculus functions satisfy the scalar inequality on the spectrum. -/
theorem cfc_sine_sq (L : ℝ) (H : A) (hL : 0 < L) (hH : IsSelfAdjoint H) :
    (cfc (fun x : ℝ => x - L * Real.sin (x/L)) H)^2 ≤
      cfc (fun x : ℝ => x^4 / (4*L^2)) H := by
  rw [← cfc_pow _ 2 H (by fun_prop) hH]
  exact cfc_mono (fun x _ => scaled_sine_sq L x hL) (by fun_prop) (by fun_prop)

/-- The same operator inequality in the manuscript's notation, using the
positive scalar multiple of the fourth power on the right. -/
theorem operator_sine_sq (L : ℝ) (H : A) (hL : 0 < L) (hH : IsSelfAdjoint H) :
    (H - L • cfc (fun x : ℝ => Real.sin (x/L)) H)^2 ≤
      ((1 / (4*L^2)) : ℝ) • H^4 := by
  have h := cfc_sine_sq L H hL hH
  rw [cfc_sub (a := H) (f := fun x : ℝ => x) (g := fun x : ℝ => L * Real.sin (x/L))
      (by fun_prop) (by fun_prop),
      cfc_id' ℝ H hH, cfc_const_mul L _ H (by fun_prop)] at h
  have hp : cfc (fun x : ℝ => x^4/(4*L^2)) H = ((1/(4*L^2)) : ℝ) • H^4 := by
    simp_rw [div_eq_mul_inv]
    rw [show (fun x : ℝ => x^4 * (4*L^2)⁻¹) = (fun x : ℝ => (4*L^2)⁻¹ * x^4) from
      funext (fun _ => mul_comm _ _)]
    rw [cfc_const_mul _ _ H (by fun_prop), cfc_pow_id H 4 hH]
    simp
  exact hp ▸ h

/-- The ordinary positive trace can now be applied to the exact CFC order
inequality.  J denotes its Hilbert-space realization (the quotient by the
trace nullspace and completion); the square norm identity specifies that
realization without assuming faithfulness of the trace. -/
theorem tracial_sine_error {E : Type*} [NormedAddCommGroup E]
    (J : A → E) (τ : A →ₗ[ℝ] ℝ) (hτ : Monotone τ)
    (hJ : ∀ X, ‖J X‖^2 = τ (star X * X))
    (L : ℝ) (H : A) (hL : 0 < L) (hH : IsSelfAdjoint H) :
    ‖J (H - L • cfc (fun x : ℝ => Real.sin (x/L)) H)‖ ≤
      Real.sqrt (τ (H^4)) / (2*L) := by
  let X := H - L • cfc (fun x : ℝ => Real.sin (x/L)) H
  have hX : IsSelfAdjoint X :=
    hH.sub ((show IsSelfAdjoint L by rfl).smul (cfc_predicate (fun x : ℝ => Real.sin (x/L)) H))
  have h := hτ (operator_sine_sq L H hL hH)
  change τ (X^2) ≤ τ (((1/(4*L^2)) : ℝ) • H^4) at h
  have hf : 0 ≤ τ (H^4) := by
    have hpos : 0 ≤ H^4 := by
      rw [show H^4 = (H^2)*(H^2) by noncomm_ring]
      exact (hH.pow 2).mul_self_nonneg
    simpa using hτ hpos
  rw [map_smul, smul_eq_mul] at h
  have hnorm := hJ X
  rw [hX.star_eq, ← pow_two] at hnorm
  have hsq : ‖J X‖^2 ≤ (Real.sqrt (τ (H^4))/(2*L))^2 := by
    rw [hnorm, div_pow, Real.sq_sqrt hf]
    convert h using 1
    ring
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [pow_two] using hsq)

/-- Functional-calculus rotations have precisely the two squared marginals
used in the positive replacement. -/
theorem rotation_identities (t : A) (ht : IsSelfAdjoint t) :
    let Tp := cfc (fun x : ℝ => (Real.cos x + Real.sin x)/Real.sqrt 2) t
    let Tm := cfc (fun x : ℝ => (Real.cos x - Real.sin x)/Real.sqrt 2) t
    IsSelfAdjoint Tp ∧ IsSelfAdjoint Tm ∧
    Tp^2 + Tm^2 = 1 ∧ Tp^2 - Tm^2 = cfc (fun x : ℝ => Real.sin (2*x)) t := by
  dsimp
  refine ⟨cfc_predicate _ _, cfc_predicate _ _, ?_, ?_⟩
  · rw [← cfc_pow _ 2 t (by fun_prop) ht, ← cfc_pow _ 2 t (by fun_prop) ht,
      ← cfc_add (a := t) (fun x : ℝ => ((Real.cos x+Real.sin x)/Real.sqrt 2)^2) (fun x : ℝ => ((Real.cos x-Real.sin x)/Real.sqrt 2)^2) (by fun_prop) (by fun_prop), ← cfc_one ℝ t ht]
    congr 1
    funext x
    have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  · rw [← cfc_pow _ 2 t (by fun_prop) ht, ← cfc_pow _ 2 t (by fun_prop) ht,
      ← cfc_sub (a := t) (f := fun x : ℝ => ((Real.cos x+Real.sin x)/Real.sqrt 2)^2) (g := fun x : ℝ => ((Real.cos x-Real.sin x)/Real.sqrt 2)^2) (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    rw [Real.sin_two_mul]
    have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith

end FunctionalCalculus

section OrderedSandwich
variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} [Fintype ι]

/-- Every refined effect in the manuscript is positive. -/
theorem refined_effect_positive (M : ι → A) (Tplus Tminus : A)
    (hM : ∀ e, 0 ≤ M e)
    (hplus : IsSelfAdjoint Tplus) (hminus : IsSelfAdjoint Tminus)
    (σ : Bool) (e : ι) :
    0 ≤ (if σ then Tplus else Tminus) * M e * (if σ then Tplus else Tminus) := by
  cases σ
  · simpa using hminus.conjugate_nonneg (hM e)
  · simpa using hplus.conjugate_nonneg (hM e)

/-- The refined effects form a normalized family, with no commutativity assumption. -/
theorem refined_effect_normalization (M : ι → A) (Tplus Tminus : A)
    (hM : ∑ e, M e = 1) (hT : Tplus*Tplus+Tminus*Tminus = 1) :
    (∑ e, Tplus*M e*Tplus) + ∑ e, Tminus*M e*Tminus = 1 := by
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hM, mul_one]
  exact hT

/-- Grouping positive effects along an arbitrary map still gives positive,
normalized effects, so repeated replacement signs are allowed. -/
theorem grouped_effects (M : ι → A) (hM : ∀ e, 0 ≤ M e)
    (hSum : ∑ e, M e = 1) {κ : Type*} [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    (∀ k, 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => f e = k), M e) ∧
    (∑ k, ∑ e ∈ Finset.univ.filter (fun e => f e = k), M e) = 1 := by
  constructor
  · intro k
    exact Finset.sum_nonneg (fun e _ => hM e)
  · classical
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f) (by simp)]
    exact hSum
end OrderedSandwich

section ClosureAndProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuous replacement map preserving the original family also preserves
its closure, as required because the minimizer need not lie in the algebra. -/
theorem replacement_closure (D : Set E) (F : E → E)
    (hF : Continuous F) (hm : MapsTo F D D) :
    MapsTo F (closure D) (closure D) := by
  intro x hx
  have hsub : D ⊆ F ⁻¹' closure D := fun y hy => subset_closure (hm hy)
  exact closure_minimal hsub (isClosed_closure.preimage hF) hx

/-- Existence and the variational inequality for the metric projection. -/
theorem closed_convex_projection [CompleteSpace E] (D : Set E)
    (hne : D.Nonempty) (hc : IsClosed D) (hconv : Convex ℝ D) (B : E) :
    ∃ Y ∈ D, (‖B-Y‖ = ⨅ w : D, ‖B-w‖) ∧
      ∀ Z ∈ D, ⟪B-Y,Z-Y⟫_ℝ ≤ 0 := by
  obtain ⟨Y, hy, hm⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hconv B
  exact ⟨Y, hy, hm, (norm_eq_iInf_iff_real_inner_le_zero hconv hy).mp hm⟩
end ClosureAndProjection

section TracialConjugation
variable {A : Type*} [Ring A] [StarRing A]
variable {E : Type*} [NormedAddCommGroup E]

/-- Traciality and the Hilbert-square-norm identity imply exact unitary
conjugation invariance. No faithful trace or invertibility of the embedding
is assumed. -/
theorem tracial_unitary_conjugation (J : A → E) (τ : A → ℝ)
    (hJ : ∀ X, ‖J X‖^2 = τ (star X*X))
    (hτ : ∀ X Y, τ (X*Y) = τ (Y*X))
    (U X : A) (hU : U ∈ unitary A) :
    ‖J (U*X*star U)‖ = ‖J X‖ := by
  have hU1 := (unitary.mem_iff.mp hU).1
  have he : star (U*X*star U)*(U*X*star U) = U*(star X*X)*star U := by
    rw [star_mul, star_mul, star_star]
    calc
      U * (star X * star U) * (U * X * star U) =
          U * (star X * (star U * U) * X) * star U := by noncomm_ring
      _ = U*(star X*X)*star U := by rw [hU1,mul_one]
  have hn : ‖J (U*X*star U)‖^2 = ‖J X‖^2 := by
    rw [hJ, hJ, he, hτ (U*(star X*X)) (star U), ← mul_assoc, hU1, one_mul]
  exact le_antisymm (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using hn.le))
    (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using hn.ge))
end TracialConjugation

section ExponentialPath
open NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit differentiation of the noncommutative exponential conjugation
path, preserving the order of all factors. -/
theorem exp_conjugation_derivative (S X : A) (u : ℝ) :
    HasDerivAt
      (fun v : ℝ => exp ℝ (v • S)*X*exp ℝ (v • (-S)))
      (exp ℝ (u • S)*(S*X-X*S)*exp ℝ (u • (-S))) u := by
  have h₁ := hasDerivAt_exp_smul_const S u
  have h₂ := hasDerivAt_exp_smul_const' (-S) u
  convert (h₁.mul_const X).mul h₂ using 1
  noncomm_ring

/-- The path estimate in Lemma 5.1, for any Hilbert realization of a tracial
algebra.  The norm estimate follows from the derivative, the mean-value
inequality on [0,1], and tracial unitary conjugation invariance. -/
theorem exp_commutator_bound [StarRing A] [ContinuousStar A] [StarModule ℝ A]
    (J : A →L[ℝ] E) (τ : A → ℝ)
    (hJ : ∀ X, ‖J X‖^2 = τ (star X*X))
    (hτ : ∀ X Y, τ (X*Y) = τ (Y*X))
    (S X : A) (hS : star S = -S) :
    ‖J (exp ℝ S*X*exp ℝ (-S)) - J X‖ ≤ ‖J (S*X-X*S)‖ := by
  let f := fun u : ℝ => J (exp ℝ (u • S)*X*exp ℝ (u • (-S)))
  let f' := fun u : ℝ => J (exp ℝ (u • S)*(S*X-X*S)*exp ℝ (u • (-S)))
  have hder (u : ℝ) : HasDerivAt f (f' u) u := by
    exact J.hasFDerivAt.comp_hasDerivAt u (exp_conjugation_derivative S X u)
  have hbound (u : ℝ) : ‖f' u‖ ≤ ‖J (S*X-X*S)‖ := by
    have hsk : u • S ∈ skewAdjoint A := by
      rw [skewAdjoint.mem_iff, star_smul, star_trivial, hS, smul_neg]
    have hU := exp_mem_unitary_of_mem_skewAdjoint ℝ hsk
    have hstar : star (exp ℝ (u • S)) = exp ℝ (u • (-S)) := by
      rw [star_exp, star_smul, star_trivial, hS]
    dsimp [f']
    rw [← hstar, tracial_unitary_conjugation J τ hJ hτ _ _ hU]
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun u _ => (hder u).hasDerivWithinAt) (fun u _ => hbound u)
  simpa [f, exp_zero] using hm
end ExponentialPath

section NormalizedCommutator
open NormedSpace Complex
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [ContinuousStar A]
  [StarModule ℂ A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact normalization 1/(2L) in the commutator estimate, with
S = i H/(2L). -/
theorem normalized_exp_commutator_bound
    (J : A →L[ℝ] E) (τ : A → ℝ)
    (hJ : ∀ X, ‖J X‖^2 = τ (star X*X))
    (hτ : ∀ X Y, τ (X*Y) = τ (Y*X))
    (L : ℝ) (hL : 0 < L) (H X : A) (hH : IsSelfAdjoint H) :
    let S : A := (1/(2*L) : ℝ) • (Complex.I • H)
    ‖J (exp ℂ S*X*exp ℂ (-S)) - J X‖ ≤ ‖J (H*X-X*H)‖ / (2*L) := by
  dsimp
  let c : ℝ := 1/(2*L)
  let S : A := c • (Complex.I • H)
  have hS : star S = -S := by
    dsimp [S]
    simp [star_smul, hH.star_eq, smul_neg]
  have h := exp_commutator_bound (A := A) (E := E) J τ hJ hτ S X hS
  have hcomm : S*X-X*S = c • (Complex.I • (H*X-X*H)) := by
    dsimp [S]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_sub, smul_sub]
  have hI (T : A) : ‖J (Complex.I • T)‖ = ‖J T‖ := by
    have he : star (Complex.I • T)*(Complex.I • T) = star T*T := by
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      simp [Complex.conj_I, star_def]
    have hn : ‖J (Complex.I • T)‖^2 = ‖J T‖^2 := by rw [hJ,hJ,he]
    exact le_antisymm
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using hn.le))
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using hn.ge))
  rw [hcomm, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ c from by dsimp [c]; positivity), hI] at h
  rw [NormedSpace.exp_eq_exp ℝ ℂ A] at h
  change ‖J (exp ℂ S*X*exp ℂ (-S)) - J X‖ ≤ ‖J (H*X-X*H)‖/(2*L)
  convert h using 1
  dsimp [c]
  ring
end NormalizedCommutator

section ProjectionArithmetic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

theorem orthogonal_cross_identity (Q : E → E) (R Y : E)
    (hQ : ⟪Q R, Q Y⟫ = ⟪R, Y⟫) :
    2 * ⟪R, Y⟫ - ⟪R, Q Y⟫ - ⟪Q R, Y⟫ =
      ⟪R - Q R, Y - Q Y⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hQ]
  ring

theorem four_inner_le_norm_add_sq (x y : E) :
    4 * ⟪x, y⟫ ≤ ‖x + y‖ ^ 2 := by
  have h := sq_nonneg ‖x - y‖
  rw [@norm_sub_sq ℝ] at h
  rw [@norm_add_sq ℝ]
  simp only [RCLike.re_to_real] at *
  linarith

theorem cross_bound (Q : E → E) (R Y : E)
    (hQ : ⟪Q R, Q Y⟫ = ⟪R, Y⟫)
    (hadd : Q (R + Y) = Q R + Q Y) :
    2 * ⟪R, Y⟫ - ⟪R, Q Y⟫ - ⟪Q R, Y⟫ ≤
      ‖R + Y - Q (R + Y)‖ ^ 2 / 4 := by
  rw [orthogonal_cross_identity Q R Y hQ, hadd]
  have he : R - Q R + (Y - Q Y) = R + Y - (Q R + Q Y) := by abel
  have h := four_inner_le_norm_add_sq (R-Q R) (Y-Q Y)
  rw [he] at h
  linarith

/-- The exact scalar estimate at the end of Lemma 5.1 (V10).
    u is the residual HS norm, a the fourth-norm squared divided by 2L,
    and b the aggregate commutator norm divided by 2L. -/
theorem residual_bound (u a b : ℝ)
    (_hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : u^2 ≤ a*u + b^2/8) : u ≤ a+b := by
  by_contra! hn
  have hpos : 0 < u - a - b := by linarith
  have hp : 0 ≤ a+b := add_nonneg ha hb
  have hmul := mul_pos hpos (show 0 < u by linarith)
  have hbmul := mul_nonneg hb (show 0 ≤ u-b by linarith)
  nlinarith [sq_nonneg b]

/-- The variational inequality implies the one-coordinate error estimate
    once the replacement family has been constructed. -/
theorem projection_coordinate
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (R Y Z : ι → E) (e : E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hvar : ∑ j ∈ s, ⟪R j, Z j - Y j⟫ ≤ 0)
    (hreplace : Z i - Y i = R i - e)
    (he : ‖e‖ ≤ a)
    (hother : ∑ j ∈ s.erase i, ⟪R j, Y j - Z j⟫ ≤ b^2/8) :
    ‖R i‖ ≤ a+b := by
  have hv : ⟪R i, Z i - Y i⟫ +
      ∑ j ∈ s.erase i, ⟪R j, Z j - Y j⟫ ≤ 0 := by
    rw [add_comm, Finset.sum_erase_add _ _ hi]
    exact hvar
  rw [hreplace, inner_sub_right, real_inner_self_eq_norm_sq] at hv
  have hs : (∑ j ∈ s.erase i, ⟪R j, Y j - Z j⟫) =
      -(∑ j ∈ s.erase i, ⟪R j, Z j - Y j⟫) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← inner_neg_right]
    congr 1
    abel
  rw [hs] at hother
  have hcs := real_inner_le_norm (R i) e
  have he' := mul_le_mul_of_nonneg_left he (norm_nonneg (R i))
  apply residual_bound _ _ _ (norm_nonneg _) ha hb
  linarith

/-- If Q preserves inner products and addition and the constructed
replacement has the manuscript's off-diagonal formula, the estimate
reduces to bounds on the one-coordinate error and on Q(B)-B.
Here d j is the normalized commutator bound and b its aggregate. -/
theorem projection_from_conjugation
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (R Y Z : ι → E) (Q : E → E) (e : E)
    (d : ι → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hvar : ∑ j ∈ s, ⟪R j, Z j - Y j⟫ ≤ 0)
    (hreplace : Z i - Y i = R i - e) (he : ‖e‖ ≤ a)
    (hQ : ∀ x y, ⟪Q x, Q y⟫ = ⟪x, y⟫)
    (hadd : ∀ x y, Q (x+y) = Q x + Q y)
    (hd : ∀ j ∈ s.erase i, 0 ≤ d j)
    (hcomm : ∀ j ∈ s.erase i, ‖R j + Y j - Q (R j + Y j)‖ ≤ d j)
    (haggregate : ∑ j ∈ s.erase i, (d j)^2 ≤ b^2)
    (hphi : ∀ j ∈ s.erase i,
      2 * ⟪R j, Y j - Z j⟫ =
        2 * ⟪R j,Y j⟫ - ⟪R j,Q (Y j)⟫ - ⟪Q (R j),Y j⟫) :
    ‖R i‖ ≤ a+b := by
  apply projection_coordinate s i hi R Y Z e a b ha hb hvar hreplace he
  calc
    (∑ j ∈ s.erase i, ⟪R j, Y j-Z j⟫) ≤ ∑ j ∈ s.erase i, (d j)^2 / 8 := by
      apply Finset.sum_le_sum
      intro j hj
      have hc := cross_bound Q (R j) (Y j) (hQ _ _) (hadd _ _)
      have hd2 := mul_le_mul (hcomm j hj) (hcomm j hj)
        (norm_nonneg _) (hd j hj)
      rw [← hphi j hj] at hc
      nlinarith only [hc,hd2]
    _ = (∑ j ∈ s.erase i, (d j)^2) / 8 := by rw [Finset.sum_div]
    _ ≤ b^2 / 8 := by linarith

end ProjectionArithmetic
section IntegratedLemma51
open NormedSpace Complex
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [ContinuousStar A]
  [StarModule ℂ A] [PartialOrder A] [StarOrderedRing A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrated one-coordinate estimate in Lemma 5.1, with its exact constant.
Remaining representation premises: J is the trace Hilbert realization;
Q is the extension of exponential conjugation and Z is the continuous
positive-family replacement at the metric projection. We prove the analytic
estimates rather than stipulate them. -/
theorem lemma51_conditional
    (J : A →L[ℝ] E) (τ : A →ₗ[ℝ] ℝ) (hτ : Monotone τ)
    (hJ : ∀ X, ‖J X‖^2 = τ (star X*X))
    (hτcyc : ∀ X Y, τ (X*Y) = τ (Y*X))
    (L : ℝ) (hL : 0 < L) (B : ι → A) (i : ι) (hH : IsSelfAdjoint (B i))
    (Y Z : ι → E) (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : ∀ X, Q (J X) = J (exp ℂ ((1/(2*L) : ℝ) • (Complex.I • (B i))) * X *
       exp ℂ (-((1/(2*L) : ℝ) • (Complex.I • (B i))))))
    (hvar : ∑ j, @inner ℝ E _ (J (B j)-Y j) (Z j-Y j) ≤ 0)
    (hZi : Z i = J (L • cfc (fun x : ℝ => Real.sin (x/L)) (B i)))
    (hZj : ∀ j ≠ i, Z j = (1/2 : ℝ) • (Q (Y j)+Q.symm (Y j))) :
    ‖J (B i)-Y i‖ ≤
      (Real.sqrt (τ ((B i)^4)) +
        Real.sqrt (∑ j, ‖J (B i*B j-B j*B i)‖^2)) / (2*L) := by
  let R := fun j => J (B j)-Y j
  let e := J (B i - L • cfc (fun x : ℝ => Real.sin (x/L)) (B i))
  let a := Real.sqrt (τ ((B i)^4)) / (2*L)
  let d := fun j => ‖J (B i*B j-B j*B i)‖ / (2*L)
  let b := Real.sqrt (∑ j, ‖J (B i*B j-B j*B i)‖^2) / (2*L)
  have hA : 0 ≤ a := by dsimp [a]; positivity
  have hB : 0 ≤ b := by dsimp [b]; positivity
  have hreplace : Z i-Y i = R i-e := by
    rw [hZi]
    dsimp [R,e]
    rw [map_sub]
    abel
  have he : ‖e‖ ≤ a := tracial_sine_error J τ hτ hJ L (B i) hL hH
  have hcomm (j : ι) : ‖R j + Y j - Q (R j + Y j)‖ ≤ d j := by
    have h := normalized_exp_commutator_bound J τ hJ hτcyc L hL (B i) (B j) hH
    dsimp [R,d]
    rw [sub_add_cancel, hQ, norm_sub_rev]
    exact h
  have hAgg : ∑ j ∈ (Finset.univ : Finset ι).erase i, (d j)^2 ≤ b^2 := by
    dsimp [d,b]
    simp_rw [div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    intro j _ _
    positivity
  have hphi (j : ι) (hj : j ∈ (Finset.univ : Finset ι).erase i) :
      2 * @inner ℝ E _ (R j) (Y j-Z j) =
        2 * @inner ℝ E _ (R j) (Y j) - @inner ℝ E _ (R j) (Q (Y j)) - @inner ℝ E _ (Q (R j)) (Y j) := by
    rw [hZj j (Finset.ne_of_mem_erase hj), inner_sub_right, inner_smul_right, inner_add_right]
    rw [← Q.inner_map_eq_flip]
    ring
  have result := projection_from_conjugation Finset.univ i (Finset.mem_univ i) R Y Z Q e d a b
    hA hB hvar hreplace he (fun x y => Q.inner_map_map x y) (fun x y => Q.map_add x y)
    (fun j _ => by dsimp [d]; positivity) (fun j _ => hcomm j) hAgg hphi
  calc
    ‖J (B i)-Y i‖ ≤ a+b := result
    _ = _ := by dsimp [a,b]; ring
end IntegratedLemma51

#print axioms lemma51_conditional
#print axioms tracial_unitary_conjugation
#print axioms exp_conjugation_derivative
#print axioms exp_commutator_bound
#print axioms normalized_exp_commutator_bound
#print axioms scaled_sine_sq
#print axioms cfc_sine_sq
#print axioms operator_sine_sq
#print axioms tracial_sine_error
#print axioms rotation_identities
#print axioms refined_effect_positive
#print axioms refined_effect_normalization
#print axioms grouped_effects
#print axioms replacement_closure
#print axioms closed_convex_projection
end QuditLemma51
