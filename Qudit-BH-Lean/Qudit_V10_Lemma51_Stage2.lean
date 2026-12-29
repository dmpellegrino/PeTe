/- Continuation of Qudit_V10_Lemma51: actual POVM replacement and CFC identity.
   Lean 4.19.0 / Mathlib v4.19.0. -/
import Qudit_V10_Lemma51
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open scoped BigOperators InnerProductSpace
open Set NormedSpace Complex
namespace QuditLemma51Stage2
set_option maxHeartbeats 1000000

section Euler
variable {A : Type*} [CStarAlgebra A]

/-- The Euler identity in a unital C*-algebra, for the exponential defined
by its norm-convergent power series and the continuous functional calculus. -/
theorem exp_I_smul_eq (H : A) (hH : IsSelfAdjoint H) :
    exp ℂ (Complex.I • H) = cfc Real.cos H + Complex.I • cfc Real.sin H := by
  have hnormal : IsStarNormal (Complex.I • H) := hH.isStarNormal.smul _
  rw [← CFC.complex_exp_eq_normedSpace_exp hnormal,
      ← cfc_comp_const_mul Complex.I Complex.exp H (by fun_prop) hH.isStarNormal,
      cfc_real_eq_complex Real.cos hH, cfc_real_eq_complex Real.sin hH,
      ← cfc_const_mul Complex.I (fun z : ℂ => (Real.sin z.re : ℂ)) H (by fun_prop),
      ← cfc_add (a := H) (fun z : ℂ => (Real.cos z.re : ℂ))
        (fun z : ℂ => Complex.I * (Real.sin z.re : ℂ)) (by fun_prop) (by fun_prop)]
  apply cfc_congr
  intro z hz
  have hz' : ((z.re : ℝ) : ℂ) = z := hH.spectrumRestricts.rightInvOn hz
  rw [← hz']
  dsimp
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]

/-- Euler's conjugate identity. -/
theorem exp_neg_I_smul_eq (H : A) (hH : IsSelfAdjoint H) :
    exp ℂ (-(Complex.I • H)) = cfc Real.cos H - Complex.I • cfc Real.sin H := by
  have h := congrArg star (exp_I_smul_eq H hH)
  have hc : IsSelfAdjoint (cfc Real.cos H) := cfc_predicate _ _
  have hs : IsSelfAdjoint (cfc Real.sin H) := cfc_predicate _ _
  rw [star_exp, star_smul, Complex.star_def, Complex.conj_I, hH.star_eq,
      neg_smul, star_add, hc.star_eq, star_smul, Complex.star_def, Complex.conj_I,
      hs.star_eq, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- Cancellation of the mixed terms in the positive sandwich, with the
actual continuous functional-calculus rotations used in the manuscript. -/
theorem euler_sandwich (H X : A) (hH : IsSelfAdjoint H) :
    let Tp := cfc (fun x : ℝ => (Real.cos x+Real.sin x)/Real.sqrt 2) H
    let Tm := cfc (fun x : ℝ => (Real.cos x-Real.sin x)/Real.sqrt 2) H
    Tp*X*Tp + Tm*X*Tm =
      (1/2 : ℝ) • (exp ℂ (Complex.I • H)*X*exp ℂ (-(Complex.I • H)) +
        exp ℂ (-(Complex.I • H))*X*exp ℂ (Complex.I • H)) := by
  dsimp
  let C := cfc Real.cos H
  let S := cfc Real.sin H
  let r := (Real.sqrt 2)⁻¹
  have hr : r*r = (1/2 : ℝ) := by
    dsimp [r]
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp : cfc (fun x : ℝ => (Real.cos x+Real.sin x)/Real.sqrt 2) H = r • (C+S) := by
    change cfc (fun x : ℝ => (Real.cos x+Real.sin x)/Real.sqrt 2) H = _
    rw [show (fun x : ℝ => (Real.cos x+Real.sin x)/Real.sqrt 2) =
      (fun x : ℝ => r*(Real.cos x+Real.sin x)) by funext x; simp [r, div_eq_mul_inv, mul_comm],
      cfc_const_mul _ _ H (by fun_prop), cfc_add Real.cos Real.sin (a := H) (by fun_prop) (by fun_prop)]
  have hm : cfc (fun x : ℝ => (Real.cos x-Real.sin x)/Real.sqrt 2) H = r • (C-S) := by
    rw [show (fun x : ℝ => (Real.cos x-Real.sin x)/Real.sqrt 2) =
      (fun x : ℝ => r*(Real.cos x-Real.sin x)) by funext x; simp [r, div_eq_mul_inv, mul_comm],
      cfc_const_mul _ _ H (by fun_prop), cfc_sub (a := H) (f := Real.cos) (g := Real.sin) (by fun_prop) (by fun_prop)]
  rw [hp,hm,exp_I_smul_eq H hH,exp_neg_I_smul_eq H hH]
  change (r • (C+S))*X*(r • (C+S)) + (r • (C-S))*X*(r • (C-S)) =
    (1/2 : ℝ) • ((C+Complex.I • S)*X*(C-Complex.I • S) +
      (C-Complex.I • S)*X*(C+Complex.I • S))
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hr, ← smul_add]
  congr 1
  have hII : (Complex.I • S)*X*(Complex.I • S) = -(S*X*S) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hcancel (C D X : A) :
      (C+D)*X*(C-D)+(C-D)*X*(C+D) =
        C*X*C+C*X*C-(D*X*D)-(D*X*D) := by noncomm_ring
  have hsum (C S X : A) :
      (C+S)*X*(C+S)+(C-S)*X*(C-S) =
         C*X*C+C*X*C+S*X*S+S*X*S := by noncomm_ring
  rw [hcancel C (Complex.I • S) X, hsum C S X, hII]
  abel
end Euler

section FinitePOVM
variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A] [Algebra ℝ A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Signs (ι : Type*) := ι → Bool

def signR (b : Bool) : ℝ := if b then 1 else -1

def marginal (L : ℝ) (M : Signs ι → A) (j : ι) : A :=
  L • ∑ e, (signR (e j)) • M e

def IsPOVM (M : Signs ι → A) : Prop :=
  (∀ e, 0 ≤ M e) ∧ (∑ e, M e) = 1

def updateSign (i : ι) (p : Bool × Signs ι) : Signs ι := Function.update p.2 i p.1

def refined (Tp Tm : A) (M : Signs ι → A) (p : Bool × Signs ι) : A :=
  (if p.1 then Tp else Tm)*M p.2*(if p.1 then Tp else Tm)

def regroup (i : ι) (N : Bool × Signs ι → A) (e : Signs ι) : A :=
  ∑ p ∈ Finset.univ.filter (fun p => updateSign i p = e), N p

/-- Grouped scalar-sign marginals are unchanged by grouping along the
relabelling map. This works for arbitrary finite index and output sets. -/
theorem grouped_weighted_sum {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ]
    (f : β → γ) (N : β → A) (w : γ → ℝ) :
    ∑ k, w k • (∑ p ∈ Finset.univ.filter (fun p => f p = k), N p) =
      ∑ p, w (f p) • N p := by
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_fiberwise Finset.univ f (fun p => w (f p) • N p)]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]

/-- Replacement effects are positive, and their sum is still the identity. -/
theorem replacement_isPOVM (i : ι) (M : Signs ι → A) (hM : IsPOVM M)
    (Tp Tm : A) (hp : IsSelfAdjoint Tp) (hm : IsSelfAdjoint Tm)
    (hT : Tp*Tp+Tm*Tm = 1) :
    IsPOVM (regroup i (refined Tp Tm M)) := by
  have hf : ∀ p, 0 ≤ refined Tp Tm M p := by
    intro p
    exact QuditLemma51.refined_effect_positive M Tp Tm hM.1 hp hm p.1 p.2
  have hs : ∑ p, refined Tp Tm M p = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simpa [refined] using QuditLemma51.refined_effect_normalization M Tp Tm hM.2 hT
  exact QuditLemma51.grouped_effects _ hf hs (updateSign i)

/-- Replacing the i-th marginal sets it to the signed sum of squared
rotations, independently of the original effects. -/
theorem replacement_diagonal (i : ι) (M : Signs ι → A) (hM : IsPOVM M)
    (L : ℝ) (Tp Tm : A) :
    marginal L (regroup i (refined Tp Tm M)) i = L • (Tp*Tp-Tm*Tm) := by
  unfold marginal regroup
  rw [grouped_weighted_sum (updateSign i) _ (fun e => signR (e i)),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [updateSign, Function.update_self, refined, signR, Bool.true_eq, if_true,
    Bool.false_eq_true, if_false, one_smul, neg_one_smul]
  rw [Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hM.2, mul_one]
  rw [sub_eq_add_neg]

/-- Every untouched marginal is the positive sandwich of the original
marginal by the two rotations. -/
theorem replacement_offdiagonal (i j : ι) (hij : j ≠ i) (M : Signs ι → A)
    (L : ℝ) (Tp Tm : A) :
    marginal L (regroup i (refined Tp Tm M)) j =
      Tp*marginal L M j*Tp + Tm*marginal L M j*Tm := by
  unfold marginal regroup
  rw [grouped_weighted_sum (updateSign i) _ (fun e => signR (e j)),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [updateSign, Function.update_of_ne hij, refined, Bool.true_eq, if_true,
    Bool.false_eq_true, if_false]
  have hsum (T : A) :
      (∑ e, signR (e j) • (T * M e * T)) =
        T*(∑ e, signR (e j) • M e)*T := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    simp [mul_smul_comm, smul_mul_assoc]
  rw [hsum Tp, hsum Tm, smul_add]
  simp [smul_mul_assoc, mul_smul_comm]
end FinitePOVM

section ActualFeasibleSet
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Fam (ι E : Type*) := PiLp 2 (fun _ : ι => E)

noncomputable def family (J : A →L[ℝ] E) (L : ℝ) (M : Signs ι → A) : Fam ι E :=
  (WithLp.equiv 2 _).symm (fun j => J (marginal L M j))

def feasible (J : A →L[ℝ] E) (L : ℝ) : Set (Fam ι E) :=
  {Y | ∃ M : Signs ι → A, IsPOVM M ∧ Y = family J L M}

noncomputable def replacement (J : A →L[ℝ] E) (L : ℝ) (H : A) (i : ι)
    (Q : E ≃ₗᵢ[ℝ] E) (Y : Fam ι E) : Fam ι E :=
  (WithLp.equiv 2 _).symm (fun j => if j = i then J (L • cfc (fun x : ℝ => Real.sin (x/L)) H)
    else (1/2 : ℝ) • (Q (Y j)+Q.symm (Y j)))

theorem feasible_nonempty (J : A →L[ℝ] E) (L : ℝ) :
    (feasible (ι := ι) J L).Nonempty := by
  classical
  let e0 : Signs ι := fun _ => true
  let M : Signs ι → A := fun e => if e = e0 then 1 else 0
  have hM : IsPOVM M := by
    constructor
    · intro e
      dsimp [M]
      split
      · exact zero_le_one
      · exact le_rfl
    · simp [M]
  exact ⟨family J L M, M, hM, rfl⟩

theorem feasible_convex (J : A →L[ℝ] E) (L : ℝ) :
    Convex ℝ (feasible (ι := ι) J L) := by
  intro Y hy Z hz a b ha hb hab
  obtain ⟨M,hM,rfl⟩ := hy
  obtain ⟨N,hN,rfl⟩ := hz
  let P : Signs ι → A := fun e => a • M e+b • N e
  have hP : IsPOVM P := by
    constructor
    · intro e
      exact add_nonneg (smul_nonneg ha (hM.1 e)) (smul_nonneg hb (hN.1 e))
    · simp_rw [P, Finset.sum_add_distrib, ← Finset.smul_sum, hM.2, hN.2, ← add_smul, hab, one_smul]
  refine ⟨P,hP,?_⟩
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, family, WithLp.equiv_symm_pi_apply]
  unfold marginal
  simp only [P, smul_add, Finset.sum_add_distrib, map_add, map_smul]
  have he (q : ℝ) (W : Signs ι → A) :
      (∑ e, signR (e j) • (q • W e)) = q • ∑ e, signR (e j) • W e := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [smul_comm]
  rw [he a M, he b N]
  simp only [map_smul, smul_comm L]

theorem replacement_continuous (J : A →L[ℝ] E) (L : ℝ) (H : A)
    (i : ι) (Q : E ≃ₗᵢ[ℝ] E) :
    Continuous (replacement J L H i Q) := by
  unfold replacement
  apply (PiLp.continuous_equiv_symm 2 (fun _ : ι => E)).comp
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp [h, continuous_const]
  · simp only [if_neg h]
    have hc : Continuous (fun x : Fam ι E => x j) :=
      (continuous_apply j).comp (PiLp.continuous_equiv 2 _)
    exact ((Q.continuous.comp hc).add (Q.symm.continuous.comp hc)).const_smul _

/-- For the actual finite POVM feasible set, the continuous coordinate
replacement sends feasible tuples to feasible tuples. -/
theorem replacement_preserves_feasible (J : A →L[ℝ] E) (L : ℝ) (H : A)
    (hL : 0 < L) (hH : IsSelfAdjoint H) (i : ι) (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : ∀ X, Q (J X) = J (exp ℂ ((1/(2*L) : ℝ) • (Complex.I • H)) * X *
      exp ℂ (-((1/(2*L) : ℝ) • (Complex.I • H))))) :
    MapsTo (replacement J L H i Q) (feasible J L) (feasible J L) := by
  let t : A := (1/(2*L) : ℝ) • H
  let S : A := (1/(2*L) : ℝ) • (Complex.I • H)
  let U : A := exp ℂ S
  let V : A := exp ℂ (-S)
  have ht : IsSelfAdjoint t := (show IsSelfAdjoint (1/(2*L) : ℝ) by rfl).smul hH
  have hSt : Complex.I • t = S := by dsimp [t,S]; exact smul_comm _ _ _
  have hUV : U*V = 1 := by
    dsimp [U,V]
    rw [← exp_add_of_commute (Commute.refl S).neg_right, add_neg_cancel, NormedSpace.exp_zero]
  have hVU : V*U = 1 := by
    dsimp [U,V]
    rw [← exp_add_of_commute (Commute.refl S).neg_left, neg_add_cancel, NormedSpace.exp_zero]
  have hQinv (X : A) : Q.symm (J X) = J (V*X*U) := by
    apply Q.injective
    rw [Q.apply_symm_apply, hQ]
    change J X = J (U*(V*X*U)*V)
    congr 1
    calc
      X = (U*V)*X*(U*V) := by rw [hUV,one_mul,mul_one]
      _ = U*(V*X*U)*V := by noncomm_ring
  let Tp := cfc (fun x : ℝ => (Real.cos x+Real.sin x)/Real.sqrt 2) t
  let Tm := cfc (fun x : ℝ => (Real.cos x-Real.sin x)/Real.sqrt 2) t
  have hr := QuditLemma51.rotation_identities t ht
  change IsSelfAdjoint Tp ∧ IsSelfAdjoint Tm ∧
    Tp^2+Tm^2=1 ∧ Tp^2-Tm^2=cfc (fun x : ℝ => Real.sin (2*x)) t at hr
  have hsin : cfc (fun x : ℝ => Real.sin (2*x)) t = cfc (fun x : ℝ => Real.sin (x/L)) H := by
    rw [show t = (1/(2*L) : ℝ) • H by rfl,
      ← cfc_comp_const_mul (1/(2*L) : ℝ) (fun x : ℝ => Real.sin (2*x)) H (by fun_prop) hH]
    congr 1
    funext x
    congr 1
    field_simp
    ring
  intro Y hy
  obtain ⟨M,hM,rfl⟩ := hy
  let N := regroup i (refined Tp Tm M)
  have hN : IsPOVM N := replacement_isPOVM i M hM Tp Tm hr.1 hr.2.1 (by simpa only [pow_two] using hr.2.2.1)
  refine ⟨N,hN,?_⟩
  ext j
  simp only [replacement, family, WithLp.equiv_symm_pi_apply]
  by_cases hj : j=i
  · subst j
    simp only [if_pos rfl]
    rw [show marginal L N i = L • (Tp*Tp-Tm*Tm) by exact replacement_diagonal i M hM L Tp Tm]
    rw [← pow_two, ← pow_two,hr.2.2.2,hsin]
    simp
  · simp only [if_neg hj]
    rw [show marginal L N j = Tp*marginal L M j*Tp + Tm*marginal L M j*Tm by
      exact replacement_offdiagonal i j hj M L Tp Tm]
    have he := euler_sandwich t (marginal L M j) ht
    change Tp*marginal L M j*Tp + Tm*marginal L M j*Tm =
      (1/2 : ℝ) • (exp ℂ (Complex.I • t)*marginal L M j*exp ℂ (-(Complex.I • t)) +
        exp ℂ (-(Complex.I • t))*marginal L M j*exp ℂ (Complex.I • t)) at he
    rw [hSt] at he
    rw [he,map_smul,map_add,hQ,hQinv]

/-- The replacement for the closed feasible set, including limit points
which do not have an algebraic POVM realization. -/
theorem replacement_preserves_closed_feasible (J : A →L[ℝ] E) (L : ℝ) (H : A)
    (hL : 0 < L) (hH : IsSelfAdjoint H) (i : ι) (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : ∀ X, Q (J X) = J (exp ℂ ((1/(2*L) : ℝ) • (Complex.I • H)) * X *
      exp ℂ (-((1/(2*L) : ℝ) • (Complex.I • H))))) :
    MapsTo (replacement J L H i Q) (closure (feasible J L)) (closure (feasible J L)) :=
  QuditLemma51.replacement_closure _ _ (replacement_continuous J L H i Q)
    (replacement_preserves_feasible J L H hL hH i Q hQ)

/-- Lemma 5.1 with actual metric projection onto the closed positive-family
set, for a given trace Hilbert realization J and a conjugation extension Q.
No replacement or variational premise remains. -/
theorem lemma51_actual_projection
    (J : A →L[ℝ] E) (τ : A →ₗ[ℝ] ℝ) (hτ : Monotone τ)
    (hJ : ∀ X, ‖J X‖^2 = τ (star X*X))
    (hτcyc : ∀ X Y, τ (X*Y) = τ (Y*X))
    (L : ℝ) (hL : 0 < L) (B : ι → A) (i : ι) (hH : IsSelfAdjoint (B i))
    (Y : Fam ι E) (hY : Y ∈ closure (feasible J L))
    (hmin : ‖(WithLp.equiv 2 _).symm (fun j => J (B j)) - Y‖ =
      ⨅ w : closure (feasible (ι := ι) J L),
        ‖(WithLp.equiv 2 _).symm (fun j => J (B j)) - w‖)
    (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : ∀ X, Q (J X) = J (exp ℂ ((1/(2*L) : ℝ) • (Complex.I • (B i))) * X *
      exp ℂ (-((1/(2*L) : ℝ) • (Complex.I • (B i)))))) :
    ‖J (B i)-Y i‖ ≤
      (Real.sqrt (τ ((B i)^4)) +
        Real.sqrt (∑ j, ‖J (B i*B j-B j*B i)‖^2)) / (2*L) := by
  let Z := replacement J L (B i) i Q Y
  have hZ : Z ∈ closure (feasible J L) :=
    replacement_preserves_closed_feasible J L (B i) hL hH i Q hQ hY
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero (feasible_convex (ι := ι) J L).closure hY).mp hmin Z hZ
  rw [PiLp.inner_apply] at hvar
  simp only [PiLp.sub_apply, WithLp.equiv_symm_pi_apply] at hvar
  apply QuditLemma51.lemma51_conditional J τ hτ hJ hτcyc L hL B i hH (fun j => Y j)
    (fun j => Z j) Q hQ hvar
  · simp [Z,replacement]
  · intro j hj
    simp [Z,replacement,hj]
end ActualFeasibleSet

#print axioms lemma51_actual_projection
#print axioms replacement_preserves_closed_feasible
#print axioms feasible_convex
#print axioms exp_I_smul_eq
#print axioms exp_neg_I_smul_eq
#print axioms euler_sandwich
#print axioms grouped_weighted_sum
#print axioms replacement_isPOVM
#print axioms replacement_diagonal
#print axioms replacement_offdiagonal
end QuditLemma51Stage2
