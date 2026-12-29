/- Normalized Hilbert–Schmidt orthogonality for one active site. -/
import Qudit_V10_LocalHS
import Qudit_V10_Lemma61_TensorPi
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditLemma31.HS
noncomputable section
open Classical QuditLemma61 QuditAmplification QuditMatrixLeft QuditLocalHS QuditTensorTwo
local notation "H(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (H(I) →L[ℂ] H(I))
set_option maxHeartbeats 1000000
variable {I J κ ν : Type*} [Fintype I] [Fintype J] [Fintype κ] [Fintype ν]

def hsInner (X Y : Op(I)) : ℂ := ⟪matrixHS X,matrixHS Y⟫_ℂ

theorem hsInner_formula [Nonempty I] (X Y : Op(I)) :
    hsInner X Y = (1 / (Fintype.card I : ℂ)) *
      ∑ i : I, ∑ j : I, star (X (e i) j) * Y (e i) j := by
  rw [hsInner,lp.inner_eq_tsum,tsum_fintype,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [matrixHS_apply, RCLike.inner_apply, map_mul, starRingEnd_apply,col_eq_e]
  rw [← scale_conj_mul (κ := I)]
  ring

theorem hsInner_tensor₂ [Nonempty I] [Nonempty J] (X Y : Op(I)) (T S : Op(J)) :
    hsInner (tensor₂ X T) (tensor₂ Y S) = hsInner X Y * hsInner T S := by
  rw [hsInner_formula,hsInner_formula,hsInner_formula,Fintype.card_prod,Nat.cast_mul]
  simp only [Fintype.sum_prod_type,tensor₂_coord,star_mul]
  rw [div_mul_eq_div_div]
  have h : (∑ x : I, ∑ y : J, ∑ i : I, ∑ j : J,
      (star (T (e y) j) * star (X (e x) i)) * (Y (e x) i * S (e y) j)) =
      (∑ x : I, ∑ i : I, star (X (e x) i) * Y (e x) i) *
      (∑ y : J, ∑ j : J, star (T (e y) j) * S (e y) j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h]
  ring

theorem hsInner_factorized [Nonempty κ] (T S : Op(ν→κ))
    (Ts Ss : ν→Op(κ))
    (hT : ∀ x y, T (e y) x = ∏ v, Ts v (e (y v)) (x v))
    (hS : ∀ x y, S (e y) x = ∏ v, Ss v (e (y v)) (x v)) :
    hsInner T S = ∏ v, hsInner (Ts v) (Ss v) := by
  rw [hsInner_formula]
  simp_rw [hsInner_formula,hT,hS,star_prod,← Finset.prod_mul_distrib]
  rw [Fintype.card_fun,Nat.cast_pow]
  have h : (∑ i : ν→κ, ∑ j : ν→κ, ∏ v,
      star (Ts v (e (i v)) (j v)) * Ss v (e (i v)) (j v)) =
      ∏ v, ∑ i : κ, ∑ j : κ, star (Ts v (e i) j) * Ss v (e i) j := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fintype.prod_sum]
  rw [h,Finset.prod_mul_distrib]
  simp [Finset.prod_const,one_div,inv_pow]

def site (v : ν) (T : Op(κ)) : Op(ν→κ) :=
  Classical.choose (QuditTensorPi.tensorPi_exists κ ν (fun w => if w=v then T else 1))

theorem site_coord (v : ν) (T : Op(κ)) (x y : ν→κ) :
    site v T (e y) x = ∏ w, (if w=v then T else 1) (e (y w)) (x w) := by
  simpa only [inner_e,site] using
    (Classical.choose_spec (QuditTensorPi.tensorPi_exists κ ν (fun w => if w=v then T else 1)) x y)

theorem hsInner_one [Nonempty κ] : hsInner (1 : Op(κ)) 1 = 1 := by
  rw [hsInner,matrixHS_inner]
  have h : (1 : Op(κ))† = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [h]
  change normalizedTrace (1 : Op(κ)) = 1
  unfold normalizedTrace
  simp only [col_eq_e]
  have h' (i : κ) : (1 : Op(κ)) (e i) i = 1 := by
    change e i i = 1
    simp [e,lp.single_apply]
  simp [e,lp.single_apply,Fintype.card_ne_zero]

theorem hsInner_one_left [Nonempty κ] (T : Op(κ)) :
    hsInner 1 T = normalizedTrace T := by
  rw [hsInner,matrixHS_inner]
  have h : (1 : Op(κ))† = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [h]
  rfl

theorem hsInner_one_right [Nonempty κ] (T : Op(κ)) :
    hsInner T 1 = star (normalizedTrace T) := by
  unfold hsInner
  calc
    _ = star (hsInner 1 T) := (inner_conj_symm (𝕜 := ℂ) (matrixHS T) (matrixHS (1 : Op(κ)))).symm
    _ = _ := by rw [hsInner_one_left]

theorem hsInner_site [Nonempty κ] (v w : ν) (T S : Op(κ))
    (hT : normalizedTrace T = 0) (hS : normalizedTrace S = 0) :
    hsInner (site v T) (site w S) = if v=w then hsInner T S else 0 := by
  rw [hsInner_factorized _ _ _ _ (site_coord _ _) (site_coord _ _)]
  split_ifs with h
  · subst w
    rw [Finset.prod_eq_single v]
    · simp
    · intro i hi hv
      simp [hv,hsInner_one]
    · simp
  · apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [h,hsInner_one_right,hT]

def unit (p q : κ) : Op(κ) := (innerSL ℂ (e q)).smulRight (e p)

theorem unit_coord (p q i j : κ) :
    unit p q (e i) j = (if q=i then 1 else 0) * (if p=j then 1 else 0) := by
  rw [unit,ContinuousLinearMap.smulRight_apply]
  change ⟪e q,e i⟫_ℂ * e p j = _
  rw [e_inner]
  by_cases h : p=j <;> simp_all [e,lp.single_apply]

theorem unit_trace [Nonempty κ] (p q : κ) :
    normalizedTrace (unit p q) = if p=q then 1 / (Fintype.card κ : ℂ) else 0 := by
  unfold normalizedTrace
  simp only [col_eq_e,unit_coord]
  by_cases h : p=q
  · subst q
    simp only [ite_mul,one_mul,zero_mul]
    simp [eq_comm]
  · rw [if_neg h,Finset.sum_eq_zero]
    · simp
    · intro i hi
      by_cases hqi : q=i <;> by_cases hpi : p=i <;> simp_all

theorem hsInner_unit [Nonempty κ] (p q p' q' : κ) :
    hsInner (unit p q) (unit p' q') = if p=p' ∧ q=q' then 1/(Fintype.card κ : ℂ) else 0 := by
  rw [hsInner_formula]
  simp_rw [unit_coord]
  have hstar (i j : κ) : star (if i=j then (1:ℂ) else 0) = if i=j then 1 else 0 := by
    split <;> simp
  simp only [star_mul,hstar]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · by_cases hp : p=p' <;> by_cases hq : q=q' <;> simp_all [eq_comm]
    · intro j hj hq
      simp [hq.symm]
    · simp
  · intro i hi hq
    simp [hq.symm]
  · simp

theorem matrixHS_sum {α : Type*} (s : Finset α) (T : α→Op(I)) :
    matrixHS (∑ i ∈ s,T i) = ∑ i ∈ s,matrixHS (T i) := by
  ext ⟨i,j⟩
  simp [matrixHS_apply,ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.mul_sum]

theorem hsInner_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (X : α→Op(I)) (Y : β→Op(I)) :
    hsInner (∑ i ∈ s,X i) (∑ j ∈ t,Y j) = ∑ i ∈ s,∑ j ∈ t,hsInner (X i) (Y j) := by
  simp only [hsInner,matrixHS_sum,sum_inner,inner_sum]
  rw [Finset.sum_comm]

theorem hsInner_self (X : Op(I)) : hsInner X X = (‖matrixHS X‖^2 : ℝ) := by
  rw [hsInner,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Coefficients at a site are expanded in the full matrix unit basis;
    trace zero is imposed only on their sum of diagonal coefficients. -/
def block (v : ν) (Z : κ→κ→Op(J)) : Op((ν→κ)×J) :=
  ∑ p, ∑ q, tensor₂ (site v (unit p q)) (Z p q)

theorem block_cross [Nonempty κ] [Nonempty J] (v w : ν) (Z W : κ→κ→Op(J))
    (h : v≠w) (hZ : ∑ p, Z p p = 0) :
    hsInner (block v Z) (block w W) = 0 := by
  unfold block
  simp_rw [hsInner_sum,hsInner_tensor₂,hsInner_factorized _ _ _ _ (site_coord _ _) (site_coord _ _)]
  have hlocal (p q p' q' : κ) :
      (∏ i : ν, hsInner (if i=v then unit p q else 1) (if i=w then unit p' q' else 1)) =
      star (normalizedTrace (unit p q)) * normalizedTrace (unit p' q') := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
    rw [Finset.prod_eq_single w]
    · simp [h,h.symm,hsInner_one_left,hsInner_one_right,mul_comm]
    · intro i hi hiw
      have hiv : i≠v := (Finset.mem_erase.mp hi).1
      simp [hiv,hiw,hsInner_one]
    · simp [h,ne_comm]
  simp_rw [hlocal,unit_trace]
  have hc (p q p' q' : κ) :
      (star (if p=q then 1/(Fintype.card κ : ℂ) else 0) *
          (if p'=q' then 1/(Fintype.card κ : ℂ) else 0)) *
        hsInner (Z p q) (W p' q') =
      if p=q ∧ p'=q' then (star (1/(Fintype.card κ:ℂ)) * (1/(Fintype.card κ:ℂ))) *
        hsInner (Z p q) (W p' q') else 0 := by
    by_cases h1 : p=q <;> by_cases h2 : p'=q' <;> simp [h1,h2]
  simp_rw [hc]
  have hsum : (∑ p : κ, ∑ p' : κ, ∑ q : κ, ∑ q' : κ,
      if p=q ∧ p'=q' then (star (1/(Fintype.card κ:ℂ)) * (1/(Fintype.card κ:ℂ))) *
        hsInner (Z p q) (W p' q') else 0) =
      (∑ p : κ, ∑ p' : κ, (star (1/(Fintype.card κ:ℂ)) * (1/(Fintype.card κ:ℂ))) *
        hsInner (Z p p) (W p' p')) := by
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro p' hp'
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single p']
      · simp
      · intro j hj hne
        simp [hne.symm]
      · simp
    · intro j hj hne
      simp [hne.symm]
    · simp
  rw [hsum]
  simp_rw [← Finset.mul_sum]
  rw [← hsInner_sum,hZ,hsInner]
  have hz : matrixHS (0 : Op(J)) = 0 := by
    ext ⟨i,j⟩
    simp [matrixHS_apply]
  simp [hz]

theorem block_self [Nonempty κ] [Nonempty J] (v : ν) (Z : κ→κ→Op(J)) :
    hsInner (block v Z) (block v Z) =
      (1 / (Fintype.card κ : ℂ)) * ∑ p, ∑ q, hsInner (Z p q) (Z p q) := by
  unfold block
  simp_rw [hsInner_sum,hsInner_tensor₂,hsInner_factorized _ _ _ _ (site_coord _ _) (site_coord _ _)]
  have hlocal (p q p' q' : κ) :
      (∏ i : ν, hsInner (if i=v then unit p q else 1) (if i=v then unit p' q' else 1)) =
      hsInner (unit p q) (unit p' q') := by
    rw [Finset.prod_eq_single v]
    · simp
    · intro i hi hiv
      simp [hiv,hsInner_one]
    · simp
  simp_rw [hlocal,hsInner_unit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single p]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_eq_single q]
    · simp
    · intro j hj hne
      simp [hne.symm]
    · simp
  · intro p' hp' hne
    simp [hne.symm]
  · simp


theorem total_HS [Nonempty κ] [Nonempty J] (Z : ν→κ→κ→Op(J))
    (hZ : ∀ v, ∑ p, Z v p p = 0) :
    ‖matrixHS (∑ v,block v (Z v))‖^2 =
      (1/(Fintype.card κ : ℝ)) * ∑ v, ∑ p, ∑ q, ‖matrixHS (Z v p q)‖^2 := by
  have h := hsInner_sum Finset.univ Finset.univ (fun v => block v (Z v)) (fun v => block v (Z v))
  rw [hsInner_self] at h
  have hsum : (∑ v : ν, ∑ w : ν, hsInner (block v (Z v)) (block w (Z w))) =
      ∑ v : ν, hsInner (block v (Z v)) (block v (Z v)) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_eq_single v]
    · intro w hw hne
      exact block_cross v w _ _ hne.symm (hZ v)
    · simp
  rw [hsum] at h
  simp_rw [block_self,hsInner_self] at h
  rw [← Finset.mul_sum] at h
  apply Complex.ofReal_injective
  push_cast
  push_cast at h
  convert h using 1
  congr 4
  exact Subsingleton.elim _ _


end
end QuditLemma31.HS
#print axioms QuditLemma31.HS.total_HS
#print axioms QuditLemma31.HS.block_cross
#print axioms QuditLemma31.HS.block_self
#print axioms QuditLemma31.HS.hsInner_factorized
