/- Stage 3: tensor products of the concrete word-space compressing isometries. -/
import Qudit_V10_Lemma61_Stage2
open scoped BigOperators InnerProductSpace InnerProduct
set_option maxHeartbeats 1000000

namespace QuditLemma61.Stage3
noncomputable section
open Classical QuditLemma61 QuditLemma61.Stage2
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

section Mix
variable {A ν : Type*} [Fintype ν]

def configEmb (b : ν → Bool) (w : ν → Word A) : ν → Target A :=
  fun v => if b v then coordV A (w v) else coordU A (w v)

theorem configEmb_injective {b d : ν → Bool} {w z : ν → Word A}
    (h : configEmb b w = configEmb d z) :
    b = d ∧ w = z := by
  have hpoint (v : ν) : configEmb b w v = configEmb d z v := congr_fun h v
  have hb (v : ν) : b v = d v := by
    cases hbv : b v <;> cases hdv : d v <;> simp [hbv,hdv]
    · exact False.elim (embUV_disjoint A (w v) (z v) (by simpa [configEmb,hbv,hdv] using hpoint v))
    · exact False.elim (embUV_disjoint A (z v) (w v) (by simpa [configEmb,hbv,hdv] using (hpoint v).symm))
  refine ⟨funext hb,funext (fun v => ?_)⟩
  have hh := hpoint v
  rw [configEmb,configEmb,hb v] at hh
  cases hdv : d v
  · have he : embU A (w v) = embU A (z v) := by
      change coordU A (w v) = coordU A (z v)
      simpa only [hdv,Bool.false_eq_true,if_false] using hh
    exact (embU A).injective he
  · have he : embV A (w v) = embV A (z v) := by
      change coordV A (w v) = coordV A (z v)
      simpa only [hdv,if_true] using hh
    exact (embV A).injective he

def mixCoeff (s b : Bool) : ℂ := c * (if b && s then -1 else 1)

theorem mixCoeff_conj (s b : Bool) : starRingEnd ℂ (mixCoeff s b) = mixCoeff s b := by
  cases s <;> cases b <;> simp [mixCoeff,c_conj]

theorem mixCoeff_normsum (s : Bool) : ∑ b : Bool, mixCoeff s b * mixCoeff s b = 1 := by
  cases s <;> simp [mixCoeff,Fintype.sum_bool,c_mul] <;> ring

def configCoeff (σ b : ν → Bool) : ℂ := ∏ v, mixCoeff (σ v) (b v)

theorem configCoeff_conj (σ b : ν → Bool) : starRingEnd ℂ (configCoeff σ b) = configCoeff σ b := by
  simp [configCoeff,map_prod,mixCoeff_conj]

theorem configCoeff_normsum (σ : ν → Bool) :
    ∑ b : ν → Bool, configCoeff σ b * configCoeff σ b = 1 := by
  unfold configCoeff
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : ν => Bool) (fun i j => mixCoeff (σ i) j * mixCoeff (σ i) j)]
  simp only [mixCoeff_normsum,Finset.prod_const_one]

def globalMixVector (σ : ν → Bool) (w : ν → Word A) : ℓ²(ν → Target A) :=
  ∑ b : ν → Bool, configCoeff σ b • e (configEmb b w)

theorem globalMix_inner (σ : ν → Bool) (w z : ν → Word A) :
    ⟪globalMixVector σ w,globalMixVector σ z⟫_ℂ = if w = z then 1 else 0 := by
  classical
  unfold globalMixVector
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,configCoeff_conj,e_inner]
  by_cases h : w = z
  · subst z
    simp only [if_pos rfl]
    have hEq (b d : ν → Bool) : configEmb b w = configEmb d w ↔ b = d := by
      constructor
      · exact fun h => (configEmb_injective h).1
      · intro h; subst d; rfl
    simp_rw [hEq,mul_ite,mul_one,mul_zero]
    simp [configCoeff_normsum]
  · rw [if_neg h]
    have hEq (b d : ν → Bool) : configEmb b w ≠ configEmb d z :=
      fun he => h (configEmb_injective he).2
    simp [hEq]

theorem globalMix_family (σ : ν → Bool) :
    Orthonormal ℂ (globalMixVector (A:=A) σ) := by
  classical
  rw [orthonormal_iff_ite]
  exact globalMix_inner σ

def globalMixIso (σ : ν → Bool) : ℓ²(ν → Word A) →ₗᵢ[ℂ] ℓ²(ν → Target A) :=
  (globalMix_family σ).orthogonalFamily.linearIsometry

def globalMix (σ : ν → Bool) : ℓ²(ν → Word A) →L[ℂ] ℓ²(ν → Target A) :=
  (globalMixIso σ).toContinuousLinearMap

@[simp] theorem globalMix_e (σ : ν → Bool) (w : ν → Word A) :
    globalMix σ (e w) = globalMixVector σ w := by
  classical
  unfold globalMix globalMixIso
  rw [LinearIsometry.coe_toContinuousLinearMap,e,OrthogonalFamily.linearIsometry_apply_single]
  simp [LinearIsometry.toSpanSingleton_apply]

theorem globalMix_iso (σ : ν → Bool) :
    (globalMix (A:=A) σ)† ∘L globalMix σ = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (globalMixIso σ).norm_map

theorem global_compression_norm_le (σ : ν → Bool)
    (T : ℓ²(ν → Target A) →L[ℂ] ℓ²(ν → Target A)) :
    ‖compress T (globalMix σ)‖ ≤ ‖T‖ :=
  compress_norm_le _ _ (globalMix_iso σ)

end Mix

section Entries

variable {A ν : Type*} [Fintype ν]

def localEmb (b : Bool) (w : Word A) : Target A := if b then coordV A w else coordU A w

def localVector (s : Bool) (w : Word A) : ℓ²(Target A) :=
  ∑ b : Bool, mixCoeff s b • e (localEmb b w)

def localMix (s : Bool) : ℓ²(Word A) →L[ℂ] ℓ²(Target A) :=
  if s then mixMinus (U A).toContinuousLinearMap (V A).toContinuousLinearMap
  else mixPlus (U A).toContinuousLinearMap (V A).toContinuousLinearMap

theorem localMix_e (s : Bool) (w : Word A) :
    localMix s (e w) = localVector s w := by
  cases s <;> simp [localMix,localVector,Fintype.sum_bool,mixCoeff,localEmb,mixPlus,mixMinus,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    U,V,liftEmb_e,embU,embV,smul_add,smul_sub,add_comm,sub_eq_add_neg]

theorem localEntry (T : ℓ²(Target A) →L[ℂ] ℓ²(Target A)) (s : Bool) (w z : Word A) :
    ⟪e w, compress T (localMix s) (e z)⟫_ℂ =
    ∑ b : Bool, ∑ d : Bool,
      mixCoeff s b * (mixCoeff s d * ⟪e (localEmb b w),T (e (localEmb d z))⟫_ℂ) := by
  rw [compress,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,localMix_e,localMix_e]
  simp [localVector,sum_inner,inner_sum,map_sum,map_smul,inner_smul_left,inner_smul_right,mixCoeff_conj,inner_add_left,inner_add_right]
  ring

theorem double_prod_sum (F : ν → Bool → Bool → ℂ) :
    (∑ b : ν → Bool, ∑ d : ν → Bool, ∏ v, F v (b v) (d v)) =
      ∏ v, ∑ b : Bool, ∑ d : Bool, F v b d := by
  calc
    _ = ∑ b : ν → Bool, ∏ v, ∑ d : Bool, F v (b v) d := by
      apply Finset.sum_congr rfl
      intro b hb
      exact (Fintype.prod_sum (κ:=fun _ : ν => Bool) (fun v d => F v (b v) d)).symm
    _ = _ := (Fintype.prod_sum (κ:=fun _ : ν => Bool) (fun v b => ∑ d : Bool,F v b d)).symm

def Factorized (T : ℓ²(ν → Target A) →L[ℂ] ℓ²(ν → Target A))
    (Ts : ν → ℓ²(Target A) →L[ℂ] ℓ²(Target A)) : Prop :=
  ∀ x y, ⟪e x,T (e y)⟫_ℂ = ∏ v, ⟪e (x v),Ts v (e (y v))⟫_ℂ

theorem globalEntry (T : ℓ²(ν → Target A) →L[ℂ] ℓ²(ν → Target A))
    (Ts : ν → ℓ²(Target A) →L[ℂ] ℓ²(Target A)) (hT : Factorized T Ts)
    (σ : ν → Bool) (w z : ν → Word A) :
    ⟪e w,compress T (globalMix σ) (e z)⟫_ℂ =
      ∏ v, ⟪e (w v),compress (Ts v) (localMix (σ v)) (e (z v))⟫_ℂ := by
  rw [compress,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,globalMix_e,globalMix_e]
  simp only [globalMixVector,sum_inner,inner_sum,map_sum,map_smul,inner_smul_left,
    inner_smul_right,configCoeff_conj,hT,localEntry]
  unfold Factorized at hT
  simp_rw [Finset.mul_sum,hT]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : ν→Bool, ∑ d : ν→Bool, ∏ v, mixCoeff (σ v) (b v) *
      (mixCoeff (σ v) (d v) * ⟪e (localEmb (b v) (w v)),Ts v (e (localEmb (d v) (z v)))⟫_ℂ) := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro d hd
      unfold configCoeff
      rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      change mixCoeff (σ v) (d v) * (mixCoeff (σ v) (b v) * _) =
        mixCoeff (σ v) (b v) * (mixCoeff (σ v) (d v) * _)
      rw [mul_left_comm]
      rfl
    _ = _ := double_prod_sum (fun v b d => mixCoeff (σ v) b * (mixCoeff (σ v) d * ⟪e (localEmb b (w v)),Ts v (e (localEmb d (z v)))⟫_ℂ))

end Entries

section Signs

variable {ν L : Type*} [Fintype ν] [Fintype L]

def fiber (block : ν → L) (j : L) : Finset ν := Finset.univ.filter (fun v => block v = j)

def sgn (s : Bool) : ℂ := if s then -1 else 1

def signedWeight (σ : L → Bool) : ℂ := ∏ j, sgn (σ j)

theorem signedWeight_sign (σ : L → Bool) : IsSign (signedWeight σ) := by
  unfold signedWeight
  induction (Finset.univ : Finset L) using Finset.induction_on with
  | empty => exact Or.inl Finset.prod_empty
  | insert j t hj ih =>
    rw [Finset.prod_insert hj]
    apply sign_mul _ ih
    cases σ j <;> simp [sgn,IsSign]

theorem signedWeight_norm (σ : L → Bool) : ‖signedWeight σ‖ = 1 := by
  rcases signedWeight_sign σ with h|h <;> simp [h]

theorem signed_products (block : ν → L) (F : ν → Bool → ℂ) :
    (∑ σ : L → Bool, signedWeight σ * ∏ v, F v (σ (block v))) =
      ∏ j, ((∏ v ∈ fiber block j, F v false) -
            (∏ v ∈ fiber block j, F v true)) := by
  calc
    _ = ∑ σ : L → Bool, ∏ j, sgn (σ j) * ∏ v ∈ fiber block j, F v (σ j) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      unfold signedWeight
      rw [Finset.prod_mul_distrib]
      congr 1
      unfold fiber
      rw [← Finset.prod_fiberwise Finset.univ block (fun v => F v (σ (block v)))]
      apply Finset.prod_congr rfl
      intro j hj
      apply Finset.prod_congr rfl
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]
    _ = ∏ j, ∑ s : Bool, sgn s * ∏ v ∈ fiber block j, F v s :=
      (Fintype.prod_sum (κ:=fun _ : L => Bool) (fun j s => sgn s * ∏ v ∈ fiber block j, F v s)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [Fintype.sum_bool,sgn,sub_eq_add_neg,add_comm]

theorem one_active_product_diff (E : Finset ν) (F : ν → Bool → ℂ) (G : ν → ℂ)
    (x : ν) (hx : x ∈ E)
    (hactive : F x false - F x true = G x)
    (hinactive : ∀ v ∈ E, v ≠ x → F v false = G v ∧ F v true = G v) :
    (∏ v ∈ E,F v false) - (∏ v ∈ E,F v true) = ∏ v ∈ E,G v := by
  classical
  have hFalse : (∏ v ∈ E.erase x,F v false) = ∏ v ∈ E.erase x,G v := by
    apply Finset.prod_congr rfl
    intro v hv
    exact (hinactive v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1).1
  have hTrue : (∏ v ∈ E.erase x,F v true) = ∏ v ∈ E.erase x,G v := by
    apply Finset.prod_congr rfl
    intro v hv
    exact (hinactive v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1).2
  rw [← Finset.mul_prod_erase E (fun v => F v false) hx,
      ← Finset.mul_prod_erase E (fun v => F v true) hx,
      ← Finset.mul_prod_erase E G hx,hFalse,hTrue,← hactive]
  ring

theorem signed_products_reduce (block : ν → L) (F : ν → Bool → ℂ) (G : ν → ℂ)
    (h : ∀ j : L, ∃ x ∈ fiber block j, F x false - F x true = G x ∧
      ∀ v ∈ fiber block j, v ≠ x → F v false = G v ∧ F v true = G v) :
    (∑ σ : L → Bool, signedWeight σ * ∏ v, F v (σ (block v))) = ∏ v,G v := by
  rw [signed_products, ← Finset.prod_fiberwise Finset.univ block G]
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨x,hx,ha,hi⟩ := h j
  exact one_active_product_diff _ _ _ _ hx ha hi

end Signs

section FirstEstimate
variable {A ν L : Type*} [Fintype ν] [Fintype L]

def SiteRealizes (a : Option A) (T : ℓ²(Target A) →L[ℂ] ℓ²(Target A)) : Prop :=
  match a with
  | none => T = 1
  | some a => T† = T ∧ ∀ w : Word A, T (e (coordU A w)) = e (some a,some w)

theorem local_inactive (T : ℓ²(Target A) →L[ℂ] ℓ²(Target A)) (h : SiteRealizes none T)
    (s : Bool) (w z : Word A) :
    ⟪e w, compress T (localMix s) (e z)⟫_ℂ = ⟪e w, e (localSwap none z)⟫_ℂ := by
  change T = 1 at h
  subst T
  cases s
  · change ⟪e w, compress 1 (mixPlus (U A).toContinuousLinearMap (V A).toContinuousLinearMap) (e z)⟫_ℂ = ⟪e w,e z⟫_ℂ
    rw [(local_compressions_unital A).1]
    rfl
  · change ⟪e w, compress 1 (mixMinus (U A).toContinuousLinearMap (V A).toContinuousLinearMap) (e z)⟫_ℂ = ⟪e w,e z⟫_ℂ
    rw [(local_compressions_unital A).2]
    rfl

theorem local_active (a : A) (T : ℓ²(Target A) →L[ℂ] ℓ²(Target A)) (h : SiteRealizes (some a) T)
    (w z : Word A) :
    ⟪e w,compress T (localMix false) (e z)⟫_ℂ -
      ⟪e w,compress T (localMix true) (e z)⟫_ℂ = ⟪e w,e (localSwap (some a) z)⟫_ℂ := by
  rw [← inner_sub_right,← ContinuousLinearMap.sub_apply]
  change ⟪e w, (compress T (mixPlus (U A).toContinuousLinearMap (V A).toContinuousLinearMap) -
    compress T (mixMinus (U A).toContinuousLinearMap (V A).toContinuousLinearMap)) (e z)⟫_ℂ = _
  rw [local_substitution A a T h.1 h.2,wordOperator_e]
  rfl

theorem tensor_entry (S : ν → Option A) (w z : ν → Word A) :
    ⟪e w,tensorOperator S (e z)⟫_ℂ = ∏ v, ⟪e (w v),e (localSwap (S v) (z v))⟫_ℂ := by
  rw [tensorOperator_e,e_inner]
  simp_rw [e_inner]
  by_cases h : w = tensorSwap S z
  · rw [if_pos h]
    apply Eq.symm
    apply Finset.prod_eq_one
    intro v hv
    exact if_pos (congr_fun h v)
  · rw [if_neg h]
    apply Eq.symm
    have hx : ∃ v, w v ≠ tensorSwap S z v := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨v,hv⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

theorem single_block_expansion (S : ν → Option A) (block : ν → L)
    (T : ℓ²(ν → Target A) →L[ℂ] ℓ²(ν → Target A))
    (Ts : ν → ℓ²(Target A) →L[ℂ] ℓ²(Target A))
    (hT : Factorized T Ts) (hL : ∀ v, SiteRealizes (S v) (Ts v))
    (hblocks : ∀ j : L, OneInBlock (fiber block j) S) :
    (∑ σ : L → Bool, signedWeight σ • compress T (globalMix (σ ∘ block))) = tensorOperator S := by
  apply clm_ext_e
  intro z
  have hinner (w : ν → Word A) :
      ⟪e w,(∑ σ : L → Bool, signedWeight σ • compress T (globalMix (σ ∘ block))) (e z)⟫_ℂ =
      ⟪e w,tensorOperator S (e z)⟫_ℂ := by
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,inner_sum,inner_smul_right,
      globalEntry T Ts hT,tensor_entry]
    refine signed_products_reduce block
      (fun v s => ⟪e (w v),compress (Ts v) (localMix s) (e (z v))⟫_ℂ)
      (fun v => ⟪e (w v),e (localSwap (S v) (z v))⟫_ℂ) ?_
    intro j
    obtain ⟨x,hx,hSx,hS⟩ := hblocks j
    refine ⟨x,hx,?_,?_⟩
    · cases hSval : S x with
      | none => exact False.elim (hSx hSval)
      | some a =>
        have hxreal := hL x
        rw [hSval] at hxreal
        simpa [hSval] using local_active a (Ts x) hxreal (w x) (z x)
    · intro v hv hne
      have hvreal := hL v
      dsimp only
      rw [hS v hv hne] at hvreal ⊢
      exact ⟨local_inactive (Ts v) hvreal false (w v) (z v),
        local_inactive (Ts v) hvreal true (w v) (z v)⟩
  apply lp.ext
  funext w
  simpa only [inner_e] using hinner w

theorem compress_smul (T : ℓ²(ν → Target A) →L[ℂ] ℓ²(ν → Target A))
    (W : ℓ²(ν → Word A) →L[ℂ] ℓ²(ν → Target A)) (z : ℂ) :
    compress (z • T) W = z • compress T W := by
  simp [compress,ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp]

theorem compress_sum {I : Type*}
    (T : I → ℓ²(ν → Target A) →L[ℂ] ℓ²(ν → Target A))
    (W : ℓ²(ν → Word A) →L[ℂ] ℓ²(ν → Target A)) (t : Finset I) :
    compress (∑ i ∈ t,T i) W = ∑ i ∈ t,compress (T i) W := by
  induction t using Finset.induction_on with
  | empty => simp [compress]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    simp [compress,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]

theorem global_expansion {I : Type*} (t : Finset I) (a : I → ℂ) (S : I → ν → Option A)
    (block : ν → L)
    (T : I → ℓ²(ν → Target A) →L[ℂ] ℓ²(ν → Target A))
    (Ts : I → ν → ℓ²(Target A) →L[ℂ] ℓ²(Target A))
    (hT : ∀ i ∈ t, Factorized (T i) (Ts i))
    (hL : ∀ i ∈ t, ∀ v, SiteRealizes (S i v) (Ts i v))
    (hblocks : ∀ i ∈ t, ∀ j : L, OneInBlock (fiber block j) (S i)) :
    polynomial t a S =
      ∑ σ : L → Bool, signedWeight σ • compress (∑ i ∈ t, a i • T i) (globalMix (σ ∘ block)) := by
  unfold polynomial
  simp_rw [compress_sum,compress_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← single_block_expansion (S i) block (T i) (Ts i) (hT i hi) (hL i hi) (hblocks i hi),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  simp [smul_smul,mul_comm]

theorem global_compression_bound {I : Type*} (t : Finset I) (a : I → ℂ) (S : I → ν → Option A)
    (block : ν → L)
    (T : I → ℓ²(ν → Target A) →L[ℂ] ℓ²(ν → Target A))
    (Ts : I → ν → ℓ²(Target A) →L[ℂ] ℓ²(Target A))
    (hT : ∀ i ∈ t, Factorized (T i) (Ts i))
    (hL : ∀ i ∈ t, ∀ v, SiteRealizes (S i v) (Ts i v))
    (hblocks : ∀ i ∈ t, ∀ j : L, OneInBlock (fiber block j) (S i)) :
    ‖polynomial t a S‖ ≤ 2 ^ Fintype.card L * ‖∑ i ∈ t, a i • T i‖ := by
  rw [global_expansion t a S block T Ts hT hL hblocks]
  calc
    _ ≤ ∑ σ : L → Bool, ‖signedWeight σ • compress (∑ i ∈ t, a i • T i) (globalMix (σ ∘ block))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ σ : L → Bool, ‖∑ i ∈ t, a i • T i‖ := by
      apply Finset.sum_le_sum
      intro σ hσ
      calc
        _ ≤ ‖signedWeight σ‖ * ‖compress (∑ i ∈ t, a i • T i) (globalMix (σ ∘ block))‖ := norm_smul_le _ _
        _ ≤ _ := by rw [signedWeight_norm,one_mul]; exact global_compression_norm_le _ _
    _ = _ := by simp [Fintype.card_fun]

end FirstEstimate

#print axioms globalMix_iso
#print axioms globalEntry
#print axioms signed_products_reduce
#print axioms single_block_expansion
#print axioms global_compression_bound
end
end QuditLemma61.Stage3
