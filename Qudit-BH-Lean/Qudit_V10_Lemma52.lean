/- Lemma 5.2: signed norm bound from the actual trace-Hilbert projection. -/
import Qudit_V10_Lemma51_Stage3
import Mathlib.Tactic

open scoped BigOperators InnerProductSpace
open Set
namespace QuditLemma52
open QuditLemma51Stage2
set_option maxHeartbeats 1000000
noncomputable section
open Classical
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem traceJ_inner (τ : RealTrace A) (X Y : A) :
    ⟪traceJ τ X,traceJ τ Y⟫_ℝ = τ.toLinearMap (star X*Y) := by
  rw [traceJ_apply,traceJ_apply,UniformSpace.Completion.inner_coe]
  rfl

/-- A positive algebra element bounds its trace against a selfadjoint
operator by the operator norm. -/
theorem trace_positive_pair (τ : RealTrace A) (D M : A)
    (hD : IsSelfAdjoint D) (hM : 0 ≤ M) :
    |τ.toLinearMap (D*M)| ≤ ‖D‖ * τ.toLinearMap M := by
  let S := CFC.sqrt M
  have hs : S*S = M := CFC.sqrt_mul_sqrt_self M hM
  have hn : 0 ≤ S := CFC.sqrt_nonneg
  have htop := conjugate_le_conjugate_of_nonneg hD.le_algebraMap_norm_self hn
  have hbot := conjugate_le_conjugate_of_nonneg hD.neg_algebraMap_norm_le_self hn
  have hcomm : τ.toLinearMap (S*D*S) = τ.toLinearMap (D*M) := by
    rw [τ.cyclic (S*D) S, ← mul_assoc S S D, hs, τ.cyclic M D]
  have htop' := τ.monotone' htop
  have hbot' := τ.monotone' hbot
  have heq : S * algebraMap ℝ A ‖D‖ * S = ‖D‖ • M := by
    rw [show algebraMap ℝ A ‖D‖ = ‖D‖ • (1:A) by simp [Algebra.smul_def],
      mul_smul_comm,smul_mul_assoc,mul_one,hs]
  have heqn : S * (-algebraMap ℝ A ‖D‖) * S = -(‖D‖ • M) := by
    rw [mul_neg,neg_mul,heq]
  rw [hcomm,heq,map_smul,smul_eq_mul] at htop'
  rw [hcomm,heqn,map_neg,map_smul,smul_eq_mul] at hbot'
  exact abs_le.mpr ⟨hbot',htop'⟩

def signedSum (D : ι → A) (e : Signs ι) : A := ∑ i, signR (e i) • D i

theorem signedSum_selfAdjoint (D : ι → A) (hD : ∀ i, IsSelfAdjoint (D i)) (e : Signs ι) :
    IsSelfAdjoint (signedSum D e) := by
  show star (signedSum D e) = signedSum D e
  simp only [signedSum,star_sum,star_smul,star_trivial,(hD _).star_eq]

def signMax (D : ι → A) : ℝ :=
  (Finset.univ.image (fun e : Signs ι => ‖signedSum D e‖)).max'
    (by exact Finset.univ_nonempty.image _)

theorem signedSum_le_max (D : ι → A) (e : Signs ι) : ‖signedSum D e‖ ≤ signMax D :=
  by
    unfold signMax
    exact Finset.le_max' (Finset.univ.image (fun e : Signs ι => ‖signedSum D e‖))
      (‖signedSum D e‖) (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)

theorem dual_feasible (τ : RealTrace A) (L : ℝ) (hL : 0 ≤ L)
    (D : ι → A) (hD : ∀ i, IsSelfAdjoint (D i))
    (M : Signs ι → A) (hM : IsPOVM M) :
    |∑ i, ⟪traceJ τ (D i), family (traceJ τ) L M i⟫_ℝ| ≤ L*signMax D := by
  have hf : ∑ i, ⟪traceJ τ (D i),family (traceJ τ) L M i⟫_ℝ =
      L * ∑ e, τ.toLinearMap (signedSum D e * M e) := by
    simp only [family,WithLp.equiv_symm_pi_apply,marginal,map_smul,map_sum,
      real_inner_smul_right,inner_sum,traceJ_inner,(hD _).star_eq]
    rw [← Finset.mul_sum,Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    simp only [signedSum,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  rw [hf,abs_mul,abs_of_nonneg hL]
  apply mul_le_mul_of_nonneg_left _ hL
  calc
    |∑ e, τ.toLinearMap (signedSum D e * M e)| ≤
        ∑ e, |τ.toLinearMap (signedSum D e * M e)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, signMax D * τ.toLinearMap (M e) := by
      apply Finset.sum_le_sum
      intro e he
      exact (trace_positive_pair τ _ _ (signedSum_selfAdjoint D hD e) (hM.1 e)).trans
        (mul_le_mul_of_nonneg_right (signedSum_le_max D e) (by simpa using τ.monotone' (hM.1 e)))
    _ = signMax D := by
      rw [← Finset.mul_sum,← map_sum,hM.2,τ.normalized,mul_one]

theorem dual_closed (τ : RealTrace A) (L : ℝ) (hL : 0 ≤ L)
    (D : ι → A) (hD : ∀ i, IsSelfAdjoint (D i))
    (Y : Fam ι (TraceHilbert τ)) (hY : Y ∈ closure (feasible (traceJ τ) L)) :
    |∑ i, ⟪traceJ τ (D i),Y i⟫_ℝ| ≤ L*signMax D := by
  let X : Fam ι (TraceHilbert τ) := (WithLp.equiv 2 _).symm (fun i => traceJ τ (D i))
  let F : Fam ι (TraceHilbert τ) → ℝ := fun Z => |⟪X,Z⟫_ℝ|
  have hc : Continuous F := (continuous_const.inner continuous_id).abs
  have hs : feasible (ι:=ι) (traceJ τ) L ⊆ F ⁻¹' Set.Iic (L*signMax D) := by
    intro Z hZ
    obtain ⟨M,hM,rfl⟩ := hZ
    change |⟪X,family (traceJ τ) L M⟫_ℝ| ≤ _
    rw [PiLp.inner_apply]
    exact dual_feasible τ L hL D hD M hM
  have h := closure_minimal hs (isClosed_Iic.preimage hc) hY
  change |⟪X,Y⟫_ℝ| ≤ _ at h
  rw [PiLp.inner_apply] at h
  exact h

/-- Positivity preservation follows from the star-algebra identities. -/
theorem auto_nonneg (θ : A ≃⋆ₐ[ℝ] A) (X : A) (hX : 0 ≤ X) : 0 ≤ θ X := by
  let S := CFC.sqrt X
  have hS : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg
  rw [← CFC.sqrt_mul_sqrt_self X hX, map_mul]
  change 0 ≤ θ S * θ S
  -- only the first square-root factor needs a star; use the selfadjointness
  have ht : star (θ S) = θ S := by rw [← map_star,hS.star_eq]
  simpa [hS.star_eq,ht] using star_mul_self_nonneg (θ S)

def autoPre (τ : RealTrace A) (θ : A ≃⋆ₐ[ℝ] A)
    (hτ : ∀ X, τ.toLinearMap (θ X) = τ.toLinearMap X) :
    TracePre τ →ₗᵢ[ℝ] TracePre τ where
  toFun x := TracePre.ofAlg τ (θ (TracePre.val τ x))
  map_add' x y := by
    change θ (TracePre.val τ x + TracePre.val τ y) = _
    exact map_add θ _ _
  map_smul' r x := by
    change θ (r • TracePre.val τ x) = _
    exact map_smul θ _ _
  norm_map' x := by
    have h : ‖TracePre.ofAlg τ (θ (TracePre.val τ x))‖^2 = ‖x‖^2 := by
      rw [TracePre.trace_norm_sq, TracePre.trace_norm_sq]
      change τ.toLinearMap (star (θ (TracePre.val τ x))*θ (TracePre.val τ x)) = _
      rw [← map_star,← map_mul,hτ]
    exact le_antisymm
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using h.le))
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using h.ge))

def autoHilbert (τ : RealTrace A) (θ : A ≃⋆ₐ[ℝ] A)
    (hτ : ∀ X, τ.toLinearMap (θ X) = τ.toLinearMap X) :
    TraceHilbert τ →ₗᵢ[ℝ] TraceHilbert τ := extendCompletionIso (autoPre τ θ hτ)

theorem autoHilbert_apply (τ : RealTrace A) (θ : A ≃⋆ₐ[ℝ] A)
    (hτ : ∀ X, τ.toLinearMap (θ X) = τ.toLinearMap X) (X:A) :
    autoHilbert τ θ hτ (traceJ τ X) = traceJ τ (θ X) := by
  rw [traceJ_apply,traceJ_apply,autoHilbert,extendCompletionIso_coe]
  rfl

theorem autoHilbert_involutive (τ : RealTrace A) (θ : A ≃⋆ₐ[ℝ] A)
    (hτ : ∀ X, τ.toLinearMap (θ X) = τ.toLinearMap X)
    (hθ : ∀ X,θ (θ X)=X) : Function.Involutive (autoHilbert τ θ hτ) := by
  intro x
  let Q := autoHilbert τ θ hτ
  change Q (Q x) = x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (Q.continuous.comp Q.continuous) continuous_id) ?_
  intro z
  change Q (Q (traceJ τ (TracePre.val τ z))) = traceJ τ (TracePre.val τ z)
  dsimp [Q]
  rw [autoHilbert_apply,autoHilbert_apply,hθ]

def autoFamily {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →ₗᵢ[ℝ] E) (Y : Fam ι E) : Fam ι E :=
  (WithLp.equiv 2 _).symm (fun i => Q (Y i))

theorem autoFamily_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →ₗᵢ[ℝ] E) : Continuous (autoFamily (ι:=ι) Q) := by
  unfold autoFamily
  apply (PiLp.continuous_equiv_symm 2 _).comp
  exact continuous_pi fun i => Q.continuous.comp ((continuous_apply i).comp (PiLp.continuous_equiv 2 _))

theorem autoFamily_preserves (τ : RealTrace A) (θ : A ≃⋆ₐ[ℝ] A)
    (hτ : ∀ X, τ.toLinearMap (θ X) = τ.toLinearMap X) (L:ℝ) :
    MapsTo (autoFamily (ι:=ι) (autoHilbert τ θ hτ))
      (closure (feasible (traceJ τ) L)) (closure (feasible (traceJ τ) L)) := by
  apply QuditLemma51.replacement_closure _ _ (autoFamily_continuous _)
  intro Y hY
  obtain ⟨M,hM,rfl⟩ := hY
  let N := fun e => θ (M e)
  have hN : IsPOVM N := by
    constructor
    · intro e
      exact auto_nonneg θ (M e) (hM.1 e)
    · simp [N,← map_sum,hM.2]
  refine ⟨N,hN,?_⟩
  ext i
  simp only [autoFamily,family,WithLp.equiv_symm_pi_apply,autoHilbert_apply,marginal]
  congr 1
  simp [N,map_smul,map_sum]

section Involution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def halfDiff (Q : E →ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ E - Q.toContinuousLinearMap)

@[simp] theorem halfDiff_apply (Q : E →ₗᵢ[ℝ] E) (x : E) :
    halfDiff Q x = (1/2 : ℝ) • (x-Q x) := rfl

theorem halfDiff_contract (Q : E →ₗᵢ[ℝ] E) (x:E) :
    ‖halfDiff Q x‖ ≤ ‖x‖ := by
  rw [halfDiff_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := norm_sub_le x (Q x)
  rw [Q.norm_map] at h
  linarith

theorem halfDiff_inner (Q : E →ₗᵢ[ℝ] E) (hQ : Function.Involutive Q) (x y:E) :
    ⟪halfDiff Q x,y⟫_ℝ = ⟪x,halfDiff Q y⟫_ℝ := by
  have h : ⟪Q x,y⟫_ℝ = ⟪x,Q y⟫_ℝ := by
    rw [← Q.inner_map_map x (Q y),hQ]
  rw [halfDiff_apply,halfDiff_apply,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,h]

theorem halfDiff_idem (Q : E →ₗᵢ[ℝ] E) (hQ : Function.Involutive Q) (x:E) :
    halfDiff Q (halfDiff Q x) = halfDiff Q x := by
  rw [halfDiff_apply,halfDiff_apply,map_smul,map_sub,hQ]
  module

theorem halfDiff_inner_sq (Q : E →ₗᵢ[ℝ] E) (hQ : Function.Involutive Q) (x:E) :
    ⟪halfDiff Q x,x⟫_ℝ = ‖halfDiff Q x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← halfDiff_inner Q hQ,halfDiff_idem Q hQ]

theorem symmetry_ineq (Q : E →ₗᵢ[ℝ] E) (hQ : Function.Involutive Q)
    (B Y : Fam ι E)
    (hvar : ⟪B-Y, autoFamily Q Y-Y⟫_ℝ ≤ 0) :
    ∑ i, ‖halfDiff Q (Y i)‖^2 ≤ ∑ i, ⟪halfDiff Q (B i),Y i⟫_ℝ := by
  have hcoord (i : ι) : (autoFamily Q Y-Y) i = (-2:ℝ) • halfDiff Q (Y i) := by
    simp only [PiLp.sub_apply,autoFamily,WithLp.equiv_symm_pi_apply,halfDiff_apply]
    module
  rw [PiLp.inner_apply] at hvar
  simp_rw [hcoord,PiLp.sub_apply,real_inner_smul_right,inner_sub_left,
    ← halfDiff_inner Q hQ,halfDiff_inner_sq Q hQ,mul_sub] at hvar
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hvar
  linarith

theorem diagonal_lower (Q : E →ₗᵢ[ℝ] E) (b y : E)
    (hb : halfDiff Q b = b) (hclose : ‖b-y‖ ≤ ‖b‖/2) :
    ‖b‖^2/4 ≤ ‖halfDiff Q y‖^2 := by
  have h := norm_sub_le (halfDiff Q b) (halfDiff Q y)
  have hc := halfDiff_contract Q (b-y)
  rw [map_sub,hb] at hc
  have ht : ‖b‖ ≤ ‖b-halfDiff Q y‖ + ‖halfDiff Q y‖ := by
    simpa using norm_add_le (b-halfDiff Q y) (halfDiff Q y)
  have hl : ‖b‖/2 ≤ ‖halfDiff Q y‖ := by linarith
  nlinarith [norm_nonneg b,norm_nonneg (halfDiff Q y)]

end Involution

def algProj (θ : A ≃⋆ₐ[ℝ] A) (X:A) : A := (1/2 : ℝ) • (X-θ X)

theorem algProj_selfAdjoint (θ : A ≃⋆ₐ[ℝ] A) (X:A) (hX:IsSelfAdjoint X) :
    IsSelfAdjoint (algProj θ X) := by
  show star (algProj θ X) = algProj θ X
  simp [algProj,star_smul,star_sub,← map_star,hX.star_eq]

theorem algProj_trace (τ : RealTrace A) (θ : A ≃⋆ₐ[ℝ] A)
    (hτ : ∀ X, τ.toLinearMap (θ X) = τ.toLinearMap X) (X:A) :
    traceJ τ (algProj θ X) = halfDiff (autoHilbert τ θ hτ) (traceJ τ X) := by
  simp [algProj,halfDiff_apply,autoHilbert_apply]

def weightedD (θ : ι→A ≃⋆ₐ[ℝ] A) (w:ι→ℝ) (B:ι→A) (i:ι) : A :=
  ∑ v, w v • algProj (θ v) (B i)

theorem weightedD_selfAdjoint (θ : ι→A ≃⋆ₐ[ℝ] A) (w:ι→ℝ) (B:ι→A)
    (hB : ∀ i, IsSelfAdjoint (B i)) (i:ι) : IsSelfAdjoint (weightedD θ w B i) := by
  show star (weightedD θ w B i) = weightedD θ w B i
  simp only [weightedD,star_sum,star_smul,star_trivial,(algProj_selfAdjoint _ _ (hB _)).star_eq]

theorem lemma52_full (τ : RealTrace A) (L:ℝ) (hL:0<L)
    (B:ι→A) (hB:∀ i,IsSelfAdjoint (B i))
    (θ : ι→A ≃⋆ₐ[ℝ] A)
    (hτ : ∀ v X,τ.toLinearMap (θ v X) = τ.toLinearMap X)
    (hθ : ∀ v X,θ v (θ v X) = X)
    (hfix : ∀ i,algProj (θ i) (B i) = B i)
    (hcriterion : ∀ i, Real.sqrt (τ.toLinearMap ((B i)^4)) +
          Real.sqrt (∑ j, ‖traceJ τ (B i*B j-B j*B i)‖^2) ≤ L*‖traceJ τ (B i)‖)
    (w:ι→ℝ) (hw:∀ i,0≤w i) :
    ∑ i,w i*‖traceJ τ (B i)‖^2 ≤ 4*L*signMax (weightedD θ w B) := by
  let b : Fam ι (TraceHilbert τ) := (WithLp.equiv 2 _).symm (fun i => traceJ τ (B i))
  obtain ⟨Y,hY,hmin,herr⟩ := lemma51_full_exists τ L hL B hB
  let Q := fun v => autoHilbert τ (θ v) (hτ v)
  have hclose : ∀ i, ‖b i-Y i‖ ≤ ‖b i‖/2 := by
    intro i
    change ‖traceJ τ (B i)-Y i‖ ≤ ‖traceJ τ (B i)‖/2
    apply (herr i).trans
    apply (div_le_iff₀ (by positivity : 0<2*L)).mpr
    nlinarith [hcriterion i]
  have hQ : ∀ v, Function.Involutive (Q v) := fun v =>
    autoHilbert_involutive τ (θ v) (hτ v) (hθ v)
  have hvar (v:ι) : ⟪b-Y, autoFamily (Q v) Y-Y⟫_ℝ ≤ 0 := by
    have hs := autoFamily_preserves τ (θ v) (hτ v) L hY
    apply (norm_eq_iInf_iff_real_inner_le_zero
      (feasible_convex (ι:=ι) (traceJ τ) L).closure hY).mp hmin
    exact hs
  have hsym (v:ι) := symmetry_ineq (Q v) (hQ v) b Y (hvar v)
  have hbfix (i:ι) : halfDiff (Q i) (b i) = b i := by
    change halfDiff (Q i) (traceJ τ (B i)) = traceJ τ (B i)
    rw [← algProj_trace τ (θ i) (hτ i),hfix]
  have hdiag (i:ι) := diagonal_lower (Q i) (b i) (Y i) (hbfix i) (hclose i)
  have hagg : ∑ i,w i*‖b i‖^2/4 ≤
      ∑ v,w v*∑ i,⟪halfDiff (Q v) (b i),Y i⟫_ℝ := by
    apply Finset.sum_le_sum
    intro v hv
    calc
      w v*‖b v‖^2/4 = w v*(‖b v‖^2/4) := by ring
      _ ≤ w v*‖halfDiff (Q v) (Y v)‖^2 := mul_le_mul_of_nonneg_left (hdiag v) (hw v)
      _ ≤ w v*∑ i, ‖halfDiff (Q v) (Y i)‖^2 := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun i : ι => ‖halfDiff (Q v) (Y i)‖^2)
            (fun i _ => by positivity) (Finset.mem_univ v)) (hw v)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsym v) (hw v)
  have hsum : ∑ i,⟪traceJ τ (weightedD θ w B i),Y i⟫_ℝ =
      ∑ v,w v*∑ i,⟪halfDiff (Q v) (b i),Y i⟫_ℝ := by
    simp only [weightedD,map_sum,map_smul,sum_inner,real_inner_smul_left,algProj_trace]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro i hi
    rw [algProj_trace τ (θ v) (hτ v)]
    rfl
  rw [← hsum] at hagg
  have hd := dual_closed τ L hL.le (weightedD θ w B) (weightedD_selfAdjoint θ w B hB) Y hY
  have hbound := hagg.trans ((le_abs_self _).trans hd)
  rw [← Finset.sum_div] at hbound
  change (∑ i,w i*‖traceJ τ (B i)‖^2)/4 ≤ _ at hbound
  linarith

#print axioms dual_closed
#print axioms symmetry_ineq
#print axioms lemma52_full

end
end QuditLemma52
