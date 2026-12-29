import Qudit_V10_Lemma51_Stage2
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic
open scoped BigOperators InnerProductSpace
open Set NormedSpace Complex UniformSpace
namespace QuditLemma51Stage2
set_option maxHeartbeats 1000000

section TraceHilbert
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Real part of a tracial state. These properties are precisely those of
the ordinary tracial state after taking its real part. -/
structure RealTrace (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  toLinearMap : A →ₗ[ℝ] ℝ
  monotone' : Monotone toLinearMap
  cyclic : ∀ X Y, toLinearMap (X*Y) = toLinearMap (Y*X)
  star_invariant : ∀ X, toLinearMap (star X) = toLinearMap X
  normalized : toLinearMap 1 = 1

/-- A type synonym for the algebra, to carry its trace seminorm rather than
its original C*-norm. -/
def TracePre (τ : RealTrace A) := A

namespace TracePre
variable (τ : RealTrace A)
def val (x : TracePre τ) : A := x
def ofAlg (x : A) : TracePre τ := x
instance : AddCommGroup (TracePre τ) := inferInstanceAs (AddCommGroup A)
noncomputable instance : Module ℝ (TracePre τ) := inferInstanceAs (Module ℝ A)

noncomputable instance traceCore : PreInnerProductSpace.Core ℝ (TracePre τ) where
  inner x y := τ.toLinearMap (star (val τ x)*(val τ y))
  conj_inner_symm x y := by
    change τ.toLinearMap (star (val τ y)*(val τ x)) = τ.toLinearMap (star (val τ x)*(val τ y))
    rw [← τ.star_invariant (star (val τ y)*(val τ x)), star_mul, star_star]
  re_inner_nonneg x := by
    change 0 ≤ τ.toLinearMap (star (val τ x)*(val τ x))
    simpa using τ.monotone' (star_mul_self_nonneg (val τ x))
  add_left x y z := by
    change τ.toLinearMap (star ((val τ x)+(val τ y))*(val τ z)) =
      τ.toLinearMap (star (val τ x)*(val τ z)) + τ.toLinearMap (star (val τ y)*(val τ z))
    rw [star_add, add_mul, map_add]
  smul_left x y r := by
    change τ.toLinearMap (star (r • (val τ x))*(val τ y)) = r * τ.toLinearMap (star (val τ x)*(val τ y))
    rw [star_smul, star_trivial, smul_mul_assoc, map_smul, smul_eq_mul]

noncomputable instance : SeminormedAddCommGroup (TracePre τ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
noncomputable instance traceNormedSpace : NormedSpace ℝ (TracePre τ) :=
  InnerProductSpace.Core.toSeminormedSpace
noncomputable instance : InnerProductSpace ℝ (TracePre τ) where
  toNormedSpace := traceNormedSpace τ
  toInner := (traceCore τ).toInner
  norm_sq_eq_re_inner x := by
    change Real.sqrt (τ.toLinearMap (star (val τ x)*(val τ x)))^2 =
      τ.toLinearMap (star (val τ x)*(val τ x))
    exact Real.sq_sqrt (by simpa using τ.monotone' (star_mul_self_nonneg (val τ x)))
  conj_inner_symm := (traceCore τ).conj_inner_symm
  add_left := (traceCore τ).add_left
  smul_left := (traceCore τ).smul_left

theorem trace_norm_sq (x : TracePre τ) :
    ‖x‖^2 = τ.toLinearMap (star (val τ x)*(val τ x)) :=
  @InnerProductSpace.norm_sq_eq_re_inner ℝ _ _ _ _ x

/-- The trace seminorm is dominated by the C*-norm because the state is
positive and normalized. -/
theorem trace_norm_le (x : A) : ‖ofAlg τ x‖ ≤ ‖x‖ := by
  have h := τ.monotone' (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := x))
  rw [show algebraMap ℝ A (‖x‖^2) = (‖x‖^2 : ℝ) • (1 : A) by simp [Algebra.smul_def],
    map_smul, smul_eq_mul, τ.normalized, mul_one] at h
  have hn : ‖ofAlg τ x‖^2 = τ.toLinearMap (star x*x) := trace_norm_sq τ (ofAlg τ x)
  rw [← hn] at h
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using h)

noncomputable def toPre : A →L[ℝ] TracePre τ :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ofAlg τ x
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : A →ₗ[ℝ] TracePre τ)
    1 (fun x => by simpa only [one_mul] using trace_norm_le τ x)
end TracePre

/-- The Hilbert space completion automatically identifies the trace-null
subspace, so faithfulness of the state is not needed. -/
abbrev TraceHilbert (τ : RealTrace A) := Completion (TracePre τ)

noncomputable def traceJ (τ : RealTrace A) : A →L[ℝ] TraceHilbert τ :=
  Completion.toComplL.comp (TracePre.toPre τ)

theorem traceJ_apply (τ : RealTrace A) (X : A) : traceJ τ X = ((TracePre.ofAlg τ X) : TraceHilbert τ) := rfl

theorem traceJ_norm_sq (τ : RealTrace A) (X : A) :
    ‖traceJ τ X‖^2 = τ.toLinearMap (star X*X) := by
  rw [traceJ_apply, Completion.norm_coe, TracePre.trace_norm_sq]
  rfl

end TraceHilbert
section TraceUnitaryExtension
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Unitary conjugation is an isometry for the actual trace seminorm. -/
noncomputable def conjugatePre (τ : RealTrace A) (U : A) (hU : U ∈ unitary A) :
    TracePre τ →ₗᵢ[ℝ] TracePre τ where
  toFun := fun x => TracePre.ofAlg τ (U*TracePre.val τ x*star U)
  map_add' x y := by
    change U*(TracePre.val τ x+TracePre.val τ y)*star U =
      U*TracePre.val τ x*star U+U*TracePre.val τ y*star U
    rw [mul_add,add_mul]
  map_smul' r x := by
    change U*(r • TracePre.val τ x)*star U =
      r • (U*TracePre.val τ x*star U)
    rw [mul_smul_comm,smul_mul_assoc]
  norm_map' x := by
    change ‖TracePre.ofAlg τ (U*TracePre.val τ x*star U)‖ = ‖x‖
    have hU1 := (unitary.mem_iff.mp hU).1
    let X := TracePre.val τ x
    have he : star (U*X*star U)*(U*X*star U) = U*(star X*X)*star U := by
      rw [star_mul,star_mul,star_star]
      calc
        U*(star X*star U)*(U*X*star U) =
            U*(star X*(star U*U)*X)*star U := by noncomm_ring
        _ = U*(star X*X)*star U := by rw [hU1,mul_one]
    have hnorm : ‖TracePre.ofAlg τ (U*X*star U)‖^2 = ‖x‖^2 := by
      rw [TracePre.trace_norm_sq,TracePre.trace_norm_sq]
      change τ.toLinearMap (star (U*X*star U)*(U*X*star U)) = τ.toLinearMap (star X*X)
      rw [he,τ.cyclic (U*(star X*X)) (star U),← mul_assoc,hU1,one_mul]
    exact le_antisymm
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using hnorm.le))
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using hnorm.ge))

theorem conjugatePre_apply (τ : RealTrace A) (U : A) (hU : U ∈ unitary A) (x : TracePre τ) :
    conjugatePre τ U hU x = TracePre.ofAlg τ (U*TracePre.val τ x*star U) := rfl

/-- Functorial extension of a linear isometry of a possibly nonseparated
seminormed real space to the Hilbert completion. -/
noncomputable def extendCompletionIso {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (F : V →ₗᵢ[ℝ] V) : Completion V →ₗᵢ[ℝ] Completion V where
  toFun := Completion.map F
  map_add' x y := by
    have hc : Continuous (Completion.map F) := Completion.continuous_map
    refine Completion.induction_on₂ x y (isClosed_eq (hc.comp continuous_add)
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))) ?_
    intro a b
    rw [← Completion.coe_add,Completion.map_coe F.isometry.uniformContinuous,
      Completion.map_coe F.isometry.uniformContinuous,Completion.map_coe F.isometry.uniformContinuous,
      F.map_add,Completion.coe_add]
  map_smul' r x := by
    have hc : Continuous (Completion.map F) := Completion.continuous_map
    refine Completion.induction_on x
      (isClosed_eq (hc.comp (continuous_const_smul r)) (hc.const_smul r)) ?_
    intro a
    rw [← Completion.coe_smul,Completion.map_coe F.isometry.uniformContinuous,
      Completion.map_coe F.isometry.uniformContinuous,F.map_smul,Completion.coe_smul]
    rfl
  norm_map' x := by
    have hc : Continuous (Completion.map F) := Completion.continuous_map
    refine Completion.induction_on x (isClosed_eq hc.norm continuous_norm) ?_
    intro a
    change ‖Completion.map F (a : Completion V)‖ = ‖(a : Completion V)‖
    rw [Completion.map_coe F.isometry.uniformContinuous,Completion.norm_coe,
      Completion.norm_coe,F.norm_map]

theorem extendCompletionIso_coe {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (F : V →ₗᵢ[ℝ] V) (a : V) :
    extendCompletionIso F (a : Completion V) = ((F a : V) : Completion V) :=
  Completion.map_coe F.isometry.uniformContinuous a

/-- Conjugation by the adjoint of a unitary is its inverse. -/
theorem star_unitary (U : A) (hU : U ∈ unitary A) :
    star U ∈ unitary A := by
  obtain ⟨h1,h2⟩ := unitary.mem_iff.mp hU
  exact unitary.mem_iff.mpr ⟨by simpa using h2, by simpa using h1⟩

noncomputable def conjugationHilbert (τ : RealTrace A) (U : A) (hU : U ∈ unitary A) :
    TraceHilbert τ ≃ₗᵢ[ℝ] TraceHilbert τ := by
  let F := extendCompletionIso (conjugatePre τ U hU)
  let G := extendCompletionIso (conjugatePre τ (star U) (star_unitary U hU))
  have h1 := (unitary.mem_iff.mp hU).1
  have h2 := (unitary.mem_iff.mp hU).2
  have hFG : F.toLinearMap ∘ₗ G.toLinearMap = LinearMap.id := by
    ext x
    change F (G x) = x
    refine Completion.induction_on x
      (isClosed_eq (F.continuous.comp G.continuous) continuous_id) ?_
    intro a
    dsimp [F,G]
    rw [extendCompletionIso_coe,extendCompletionIso_coe]
    congr 1
    rw [conjugatePre_apply,conjugatePre_apply]
    change TracePre.ofAlg τ (U*(star U*TracePre.val τ a*star (star U))*star U) = TracePre.ofAlg τ (TracePre.val τ a)
    congr 1
    change U*(star U*TracePre.val τ a*star (star U))*star U = TracePre.val τ a
    rw [star_star]
    calc
      U*(star U*TracePre.val τ a*U)*star U =
          (U*star U)*TracePre.val τ a*(U*star U) := by noncomm_ring
      _ = _ := by rw [h2,one_mul,mul_one]
  have hGF : G.toLinearMap ∘ₗ F.toLinearMap = LinearMap.id := by
    ext x
    change G (F x) = x
    refine Completion.induction_on x
      (isClosed_eq (G.continuous.comp F.continuous) continuous_id) ?_
    intro a
    dsimp [F,G]
    rw [extendCompletionIso_coe,extendCompletionIso_coe]
    congr 1
    rw [conjugatePre_apply,conjugatePre_apply]
    change TracePre.ofAlg τ (star U*(U*TracePre.val τ a*star U)*star (star U)) = TracePre.ofAlg τ (TracePre.val τ a)
    congr 1
    change star U*(U*TracePre.val τ a*star U)*star (star U) = TracePre.val τ a
    rw [star_star]
    calc
      star U*(U*TracePre.val τ a*star U)*U =
          (star U*U)*TracePre.val τ a*(star U*U) := by noncomm_ring
      _ = _ := by rw [h1,one_mul,mul_one]
  exact LinearIsometryEquiv.ofLinearIsometry F G.toLinearMap hFG hGF

theorem conjugationHilbert_apply (τ : RealTrace A) (U : A) (hU : U ∈ unitary A) (X : A) :
    conjugationHilbert τ U hU (traceJ τ X) = traceJ τ (U*X*star U) := by
  rw [traceJ_apply,traceJ_apply]
  unfold conjugationHilbert
  change extendCompletionIso (conjugatePre τ U hU) _ = _
  rw [extendCompletionIso_coe,conjugatePre_apply]
  rfl

/-- The specific conjugation from Lemma 5.1 extends on the constructed
trace Hilbert space, with no faithfulness assumption. -/
theorem exp_conjugation_exists (τ : RealTrace A) (L : ℝ) (H : A) (hH : IsSelfAdjoint H) :
    ∃ Q : TraceHilbert τ ≃ₗᵢ[ℝ] TraceHilbert τ,
      ∀ X, Q (traceJ τ X) =
        traceJ τ (exp ℂ ((1/(2*L) : ℝ) • (Complex.I • H))*X*
          exp ℂ (-((1/(2*L) : ℝ) • (Complex.I • H)))) := by
  let S : A := (1/(2*L) : ℝ) • (Complex.I • H)
  have hs : star S = -S := by simp [S,star_smul,hH.star_eq,smul_neg]
  have hU : exp ℂ S ∈ unitary A :=
    exp_mem_unitary_of_mem_skewAdjoint ℂ (skewAdjoint.mem_iff.mpr hs)
  refine ⟨conjugationHilbert τ (exp ℂ S) hU,?_⟩
  intro X
  rw [conjugationHilbert_apply,star_exp,hs]
end TraceUnitaryExtension

section FullLemma
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lemma 5.1 for the trace Hilbert completion constructed from a normalized
positive tracial real functional. The feasible set is exactly the closure
of signed marginals of positive normalized families. All analytic,
positive-replacement, metric-projection and Hilbert-realization premises
have been derived. The functional is the real part of an ordinary tracial
state; the full real completion also contains the selfadjoint real
subspace in the manuscript and induces the same norm on it. -/
theorem lemma51_full (τ : RealTrace A) (L : ℝ) (hL : 0 < L)
    (B : ι → A) (hB : ∀ i, IsSelfAdjoint (B i))
    (Y : Fam ι (TraceHilbert τ)) (hY : Y ∈ closure (feasible (traceJ τ) L))
    (hmin : ‖(WithLp.equiv 2 _).symm (fun j => traceJ τ (B j)) - Y‖ =
      ⨅ w : closure (feasible (ι := ι) (traceJ τ) L),
        ‖(WithLp.equiv 2 _).symm (fun j => traceJ τ (B j)) - w‖) :
    ∀ i : ι, ‖traceJ τ (B i)-Y i‖ ≤
      (Real.sqrt (τ.toLinearMap ((B i)^4)) +
        Real.sqrt (∑ j, ‖traceJ τ (B i*B j-B j*B i)‖^2)) / (2*L) := by
  intro i
  obtain ⟨Q,hQ⟩ := exp_conjugation_exists τ L (B i) (hB i)
  exact lemma51_actual_projection (traceJ τ) τ.toLinearMap τ.monotone'
    (traceJ_norm_sq τ) τ.cyclic L hL B i (hB i) Y hY hmin Q hQ

/-- Existence of the metric projection and the exact coordinate estimate. -/
theorem lemma51_full_exists (τ : RealTrace A) (L : ℝ) (hL : 0 < L)
    (B : ι → A) (hB : ∀ i, IsSelfAdjoint (B i)) :
    ∃ Y : Fam ι (TraceHilbert τ), Y ∈ closure (feasible (traceJ τ) L) ∧
      (‖(WithLp.equiv 2 _).symm (fun j => traceJ τ (B j)) - Y‖ =
        ⨅ w : closure (feasible (ι := ι) (traceJ τ) L),
          ‖(WithLp.equiv 2 _).symm (fun j => traceJ τ (B j)) - w‖) ∧
      ∀ i : ι, ‖traceJ τ (B i)-Y i‖ ≤
      (Real.sqrt (τ.toLinearMap ((B i)^4)) +
        Real.sqrt (∑ j, ‖traceJ τ (B i*B j-B j*B i)‖^2)) / (2*L) := by
  letI : CompleteSpace (Fam ι (TraceHilbert τ)) :=
    (((PiLp.antilipschitzWith_equiv 2 (fun _ : ι => TraceHilbert τ)).isUniformInducing (PiLp.uniformContinuous_equiv 2 (fun _ : ι => TraceHilbert τ))).completeSpace_congr
      (WithLp.equiv 2 (ι → TraceHilbert τ)).surjective).2 inferInstance
  let D := closure (feasible (ι := ι) (traceJ τ) L)
  let X : Fam ι (TraceHilbert τ) := (WithLp.equiv 2 _).symm (fun j => traceJ τ (B j))
  obtain ⟨Y,hY,hmin,_⟩ := QuditLemma51.closed_convex_projection D
    (Set.Nonempty.mono subset_closure (feasible_nonempty (ι := ι) (traceJ τ) L))
    isClosed_closure (feasible_convex (ι := ι) (traceJ τ) L).closure X
  exact ⟨Y,hY,hmin,lemma51_full τ L hL B hB Y hY hmin⟩
end FullLemma


#print axioms lemma51_full
#print axioms lemma51_full_exists
#print axioms exp_conjugation_exists
#print axioms traceJ_norm_sq
end QuditLemma51Stage2
