/- Complementary audit for Lemma 6.1, Qudit_BH_Exponent_V10.tex.
   Actual Hilbert-space permutation isometries and compressions. -/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

namespace QuditLemma61

open scoped BigOperators InnerProductSpace
noncomputable section
open Classical
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

def e {ι : Type*} (i : ι) : ℓ²(ι) := by
  classical
  exact lp.single 2 i 1

theorem e_inner {ι : Type*} (i j : ι) :
    ⟪e i,e j⟫_ℂ = if i = j then 1 else 0 := by
  classical
  rw [e, e, lp.inner_single_left]
  by_cases h : i = j
  · subst j
    simp [lp.single_apply]
  · simp [lp.single_apply, h]

theorem inner_e {ι : Type*} (i : ι) (f : ℓ²(ι)) : ⟪e i,f⟫_ℂ = f i := by
  classical
  rw [e, lp.inner_single_left]
  simp

theorem norm_e {ι : Type*} (i : ι) : ‖e i‖ = 1 := by
  rw [e, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  simp

theorem e_family {ι κ : Type*} (f : ι ↪ κ) :
    Orthonormal ℂ (fun i => e (f i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [e_inner]
  simp [EmbeddingLike.apply_eq_iff_eq]

def liftEmb {ι κ : Type*} (f : ι ↪ κ) : ℓ²(ι) →ₗᵢ[ℂ] ℓ²(κ) :=
  (e_family f).orthogonalFamily.linearIsometry

@[simp] theorem liftEmb_e {ι κ : Type*} (f : ι ↪ κ) (i : ι) :
    liftEmb f (e i) = e (f i) := by
  classical
  unfold liftEmb
  rw [e, OrthogonalFamily.linearIsometry_apply_single]
  simp [LinearIsometry.toSpanSingleton_apply]

theorem clm_ext_e {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T S : ℓ²(ι) →L[ℂ] H) (h : ∀ i, T (e i) = S (e i)) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  intro z
  change T (lp.single 2 i z) = S (lp.single 2 i z)
  have he : lp.single (E := fun _ : ι => ℂ) 2 i z = z • e i := by
    rw [e, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, h]

def liftEquiv {ι κ : Type*} (f : ι ≃ κ) : ℓ²(ι) ≃ₗᵢ[ℂ] ℓ²(κ) :=
  LinearIsometryEquiv.ofSurjective (liftEmb f.toEmbedding) (by
    have heq : (liftEmb f.toEmbedding).toContinuousLinearMap.comp
        (liftEmb f.symm.toEmbedding).toContinuousLinearMap = ContinuousLinearMap.id ℂ ℓ²(κ) := by
      apply clm_ext_e
      intro i
      simp [liftEmb_e]
    intro y
    refine ⟨liftEmb f.symm.toEmbedding y, ?_⟩
    exact DFunLike.congr_fun heq y)

@[simp] theorem liftEquiv_e {ι κ : Type*} (f : ι ≃ κ) (i : ι) :
    liftEquiv f (e i) = e (f i) := by
  exact liftEmb_e _ _


section Words

variable (A : Type*)

def Reduced : List A → Prop
  | [] => True
  | [_] => True
  | a :: b :: w => a ≠ b ∧ Reduced (b :: w)

abbrev Word := {w : List A // Reduced A w}

def push (a : A) (w : List A) : List A :=
  match w with
  | [] => [a]
  | b :: rest => if a = b then rest else a :: b :: rest

theorem push_reduced (a : A) (w : List A) (h : Reduced A w) :
    Reduced A (push A a w) := by
  cases w with
  | nil => trivial
  | cons b w =>
    by_cases hab : a = b
    · subst b
      simp [push]
      cases w <;> simp [Reduced] at h ⊢
      exact h.2
    · simp [push, hab, Reduced, h]

theorem push_involution (a : A) (w : List A) (h : Reduced A w) :
    push A a (push A a w) = w := by
  cases w with
  | nil => simp [push]
  | cons b w =>
    by_cases hab : a = b
    · subst b
      cases w with
      | nil => simp [push]
      | cons c rest =>
        have hac : a ≠ c := (show Reduced A (a :: c :: rest) from h).1
        simp [push,hac]
    · simp [push,hab]

def wordSwap (a : A) : Word A ≃ Word A where
  toFun w := ⟨push A a w.1, push_reduced A a w.1 w.2⟩
  invFun w := ⟨push A a w.1, push_reduced A a w.1 w.2⟩
  left_inv w := Subtype.ext (push_involution A a w.1 w.2)
  right_inv w := Subtype.ext (push_involution A a w.1 w.2)

theorem wordSwap_invol (a : A) (w : Word A) :
    wordSwap A a (wordSwap A a w) = w :=
  (wordSwap A a).left_inv w

def wordOperator (a : A) : ℓ²(Word A) →L[ℂ] ℓ²(Word A) :=
  (liftEquiv (wordSwap A a)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem wordOperator_e (a : A) (w : Word A) :
    wordOperator A a (e w) = e (wordSwap A a w) :=
  liftEquiv_e _ _

theorem wordOperator_norm_map (a : A) (x : ℓ²(Word A)) :
    ‖wordOperator A a x‖ = ‖x‖ :=
  (liftEquiv (wordSwap A a)).norm_map x

theorem wordOperator_invol (a : A) :
    (wordOperator A a).comp (wordOperator A a) = ContinuousLinearMap.id ℂ ℓ²(Word A) := by
  apply clm_ext_e
  intro w
  simp [wordSwap_invol]

theorem wordOperator_self_adjoint (a : A) :
    ContinuousLinearMap.adjoint (wordOperator A a) = wordOperator A a := by
  let T := wordOperator A a
  have h : ContinuousLinearMap.adjoint T ∘L T = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).mp (wordOperator_norm_map A a)
  have h2 : T ∘L T = 1 := wordOperator_invol A a
  calc
    ContinuousLinearMap.adjoint T = ContinuousLinearMap.adjoint T ∘L (T ∘L T) := by
      rw [h2]
      rfl
    _ = (ContinuousLinearMap.adjoint T ∘L T) ∘L T := by rw [ContinuousLinearMap.comp_assoc]
    _ = T := by rw [h]; rfl

end Words


section AdjointEmbedding

variable {ι κ : Type*}

theorem adjoint_liftEmb_e (f : ι ↪ κ) (i : ι) :
    ContinuousLinearMap.adjoint (liftEmb f).toContinuousLinearMap (e (f i)) = e i := by
  have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (liftEmb f).toContinuousLinearMap).mp
    (liftEmb f).norm_map
  have h' := DFunLike.congr_fun h (e i)
  change ContinuousLinearMap.adjoint (liftEmb f).toContinuousLinearMap (liftEmb f (e i)) = e i at h'
  rw [liftEmb_e] at h'
  exact h'

theorem adjoint_liftEmb_e_zero (f : ι ↪ κ) (j : κ) (h : ∀ i, f i ≠ j) :
    ContinuousLinearMap.adjoint (liftEmb f).toContinuousLinearMap (e j) = 0 := by
  apply lp.ext
  funext i
  have hi := ContinuousLinearMap.adjoint_inner_right (liftEmb f).toContinuousLinearMap (e i) (e j)
  change ⟪e i, ContinuousLinearMap.adjoint (liftEmb f).toContinuousLinearMap (e j)⟫_ℂ =
      ⟪liftEmb f (e i), e j⟫_ℂ at hi
  rw [liftEmb_e, e_inner, if_neg (h i)] at hi
  rw [e, lp.inner_single_left] at hi
  simpa using hi

theorem liftEmb_orthogonal (f g : ι ↪ κ) (h : ∀ i j, f i ≠ g j) :
    (ContinuousLinearMap.adjoint (liftEmb f).toContinuousLinearMap).comp
      (liftEmb g).toContinuousLinearMap = 0 := by
  apply clm_ext_e
  intro j
  change ContinuousLinearMap.adjoint (liftEmb f).toContinuousLinearMap (liftEmb g (e j)) = 0
  rw [liftEmb_e]
  exact adjoint_liftEmb_e_zero f (g j) fun i => h i j

end AdjointEmbedding

section ConcreteIsometries

variable (A : Type*)

abbrev Target := Option A × Option (Word A)

def tailWord (w : Word A) : Word A :=
  ⟨w.1.tail, by
    obtain ⟨w,hw⟩ := w
    cases w with
    | nil => trivial
    | cons a w =>
      cases w with
      | nil => trivial
      | cons b w => exact hw.2⟩

def coordU (w : Word A) : Target A := (none, some w)

def coordV (w : Word A) : Target A :=
  match w.val with
  | [] => (none, none)
  | a :: _ => (some a, some (tailWord A w))

def embU : Word A ↪ Target A :=
  ⟨coordU A, fun _ _ h => Option.some.inj (congrArg Prod.snd h)⟩

theorem coordV_cons (a : A) (w : List A) (h : Reduced A (a :: w)) :
    coordV A ⟨a :: w,h⟩ = (some a, some ⟨w, (tailWord A ⟨a :: w,h⟩).2⟩) := rfl

def embV : Word A ↪ Target A :=
  ⟨coordV A, by
    rintro ⟨w,hw⟩ ⟨z,hz⟩ h
    apply Subtype.ext
    cases w <;> cases z
    · rfl
    · simp [coordV] at h
    · simp [coordV] at h
    · simp [coordV,tailWord] at h
      exact congrArg₂ List.cons h.1 h.2⟩

theorem embUV_disjoint (w z : Word A) : embU A w ≠ embV A z := by
  obtain ⟨z,hz⟩ := z
  cases z <;> simp [embU,embV,coordU,coordV]

def U : ℓ²(Word A) →ₗᵢ[ℂ] ℓ²(Target A) := liftEmb (embU A)
def V : ℓ²(Word A) →ₗᵢ[ℂ] ℓ²(Target A) := liftEmb (embV A)

theorem UV_orthogonal :
    (ContinuousLinearMap.adjoint (U A).toContinuousLinearMap).comp
      (V A).toContinuousLinearMap = 0 :=
  liftEmb_orthogonal _ _ (embUV_disjoint A)

theorem VU_orthogonal :
    (ContinuousLinearMap.adjoint (V A).toContinuousLinearMap).comp
      (U A).toContinuousLinearMap = 0 :=
  liftEmb_orthogonal _ _ (fun i j h => embUV_disjoint A j i h.symm)

end ConcreteIsometries

section Compression
open scoped InnerProduct
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def c : ℂ := (Real.sqrt 2 / 2 : ℝ)

theorem c_conj : (starRingEnd ℂ) c = c := by exact Complex.conj_ofReal _

theorem c_mul : c * c = 1/2 := by
  unfold c
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_div, Complex.ofReal_inj]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith

def mixPlus (U V : H →L[ℂ] K) := c • (U + V)
def mixMinus (U V : H →L[ℂ] K) := c • (U - V)

theorem mixPlus_adjoint_mul (U V : H →L[ℂ] K)
    (hU : U† ∘L U = 1) (hV : V† ∘L V = 1)
    (hUV : U† ∘L V = 0) (hVU : V† ∘L U = 0) :
    (mixPlus U V)† ∘L mixPlus U V = 1 := by
  simp only [mixPlus, map_smulₛₗ, c_conj, map_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, c_mul,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hU,hV,hUV,hVU]
  match_scalars <;> ring_nf <;> simp [pow_two, c_mul]

theorem mixMinus_adjoint_mul (U V : H →L[ℂ] K)
    (hU : U† ∘L U = 1) (hV : V† ∘L V = 1)
    (hUV : U† ∘L V = 0) (hVU : V† ∘L U = 0) :
    (mixMinus U V)† ∘L mixMinus U V = 1 := by
  simp only [mixMinus, map_smulₛₗ, c_conj, map_sub,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, c_mul,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hU,hV,hUV,hVU]
  match_scalars <;> ring_nf <;> simp [pow_two, c_mul]

def compress (T : K →L[ℂ] K) (W : H →L[ℂ] K) : H →L[ℂ] H :=
  W† ∘L (T ∘L W)

theorem compress_norm_le (T : K →L[ℂ] K) (W : H →L[ℂ] K) (hW : W† ∘L W = 1) :
    ‖compress T W‖ ≤ ‖T‖ := by
  have hWn (x : H) : ‖W x‖ = ‖x‖ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).mpr hW x
  have hn : ‖W‖ ≤ 1 := W.opNorm_le_bound zero_le_one fun x => by rw [hWn,one_mul]
  have ha : ‖W†‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hn
  unfold compress
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) 
  intro x
  change ‖(W†) (T (W x))‖ ≤ ‖T‖ * ‖x‖
  calc
    _ ≤ ‖W†‖ * ‖T (W x)‖ := (W†).le_opNorm _
    _ ≤ 1 * ‖T (W x)‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ ≤ ‖T‖ * ‖x‖ := by rw [one_mul, ← hWn x]; exact T.le_opNorm _

theorem compress_id (W : H →L[ℂ] K) (hW : W† ∘L W = 1) :
    compress (1 : K →L[ℂ] K) W = 1 := by
  exact hW

theorem compress_difference (T : K →L[ℂ] K) (U V : H →L[ℂ] K) :
    compress T (mixPlus U V) - compress T (mixMinus U V) =
      U† ∘L (T ∘L V) + V† ∘L (T ∘L U) := by
  simp only [compress, mixPlus, mixMinus, map_add, map_sub, map_smulₛₗ, c_conj,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, c_mul,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  match_scalars <;> ring_nf <;> simp [pow_two, c_mul]

end Compression

section Local
open scoped InnerProduct

variable (A : Type*)

theorem coordV_eq_cons (a : A) (w z : Word A) :
    coordV A z = (some a, some w) ↔ z.1 = a :: w.1 := by
  obtain ⟨z,hz⟩ := z
  cases z with
  | nil => simp [coordV]
  | cons b z =>
    simp [coordV,tailWord,Subtype.ext_iff]

theorem one_creation_direction (a : A) (w z : Word A) :
    z = wordSwap A a w ↔ z.1 = a :: w.1 ∨ w.1 = a :: z.1 := by
  obtain ⟨w,hw⟩ := w
  obtain ⟨z,hz⟩ := z
  change ((⟨z,hz⟩ : Word A) = ⟨push A a w, push_reduced A a w hw⟩) ↔ _
  rw [Subtype.mk.injEq]
  cases w with
  | nil => simp [push]
  | cons b w =>
    by_cases hab : a = b
    · subst b
      simp only [push, ↓reduceIte, List.cons.injEq, true_and]
      constructor
      · intro h
        exact Or.inr h.symm
      · rintro (h|h)
        · subst z
          exact False.elim (hz.1 rfl)
        · exact h.symm
    · simp [push,hab,Ne.symm hab]

theorem no_double_creation (a : A) (w z : Word A) :
    ¬(z.1 = a :: w.1 ∧ w.1 = a :: z.1) := by
  rintro ⟨h,h'⟩
  have h1 := congrArg List.length h
  have h2 := congrArg List.length h'
  simp at h1 h2
  omega

/-- Local cross-compression on the concrete infinite-dimensional word space.
    Hypothesis hT is exactly the local action H_a I = H_a of left multiplication. -/
theorem local_substitution (a : A) (T : ℓ²(Target A) →L[ℂ] ℓ²(Target A))
    (hTsa : T† = T)
    (hT : ∀ w : Word A, T (e (coordU A w)) = e (some a, some w)) :
    compress T (mixPlus (U A).toContinuousLinearMap (V A).toContinuousLinearMap) -
      compress T (mixMinus (U A).toContinuousLinearMap (V A).toContinuousLinearMap) =
      wordOperator A a := by
  rw [compress_difference]
  apply clm_ext_e
  intro w
  apply lp.ext
  funext z
  have h1 : ⟪e z, ((ContinuousLinearMap.adjoint (U A).toContinuousLinearMap) ∘L
        (T ∘L (V A).toContinuousLinearMap)) (e w)⟫_ℂ =
      if w.1 = a :: z.1 then 1 else 0 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, ← hTsa,
        ContinuousLinearMap.adjoint_inner_right]
    change ⟪T (U A (e z)), V A (e w)⟫_ℂ = _
    simp only [U,V,liftEmb_e]
    change ⟪T (e (coordU A z)), e (coordV A w)⟫_ℂ = _
    rw [hT,e_inner]
    have hh : ((some a,some z) = coordV A w) ↔ w.1 = a :: z.1 :=
      eq_comm.trans (coordV_eq_cons A a z w)
    by_cases h : w.1 = a :: z.1
    · rw [if_pos h, if_pos (hh.mpr h)]
    · rw [if_neg h, if_neg (fun he => h (hh.mp he))]
  have h2 : ⟪e z, ((ContinuousLinearMap.adjoint (V A).toContinuousLinearMap) ∘L
        (T ∘L (U A).toContinuousLinearMap)) (e w)⟫_ℂ =
      if z.1 = a :: w.1 then 1 else 0 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
    change ⟪V A (e z), T (U A (e w))⟫_ℂ = _
    simp only [U,V,liftEmb_e]
    change ⟪e (coordV A z), T (e (coordU A w))⟫_ℂ = _
    rw [hT, e_inner, coordV_eq_cons]
    split_ifs <;> rfl
  have h3 : ⟪e z, wordOperator A a (e w)⟫_ℂ =
      if z.1 = a :: w.1 ∨ w.1 = a :: z.1 then 1 else 0 := by
    rw [wordOperator_e,e_inner,one_creation_direction]
    split_ifs <;> rfl
  have heq : (if w.1 = a :: z.1 then (1:ℂ) else 0) +
      (if z.1 = a :: w.1 then 1 else 0) =
      (if z.1 = a :: w.1 ∨ w.1 = a :: z.1 then 1 else 0) := by
    by_cases h : z.1 = a :: w.1 <;> by_cases h' : w.1 = a :: z.1
    · exact False.elim (no_double_creation A a w z ⟨h,h'⟩)
    · rw [if_neg h', if_pos h, if_pos (Or.inl h), zero_add]
    · rw [if_pos h', if_neg h, if_pos (Or.inr h'), add_zero]
    · rw [if_neg h', if_neg h, if_neg (not_or_intro h h'), add_zero]
  have hi : ⟪e z, (((ContinuousLinearMap.adjoint (U A).toContinuousLinearMap) ∘L
        (T ∘L (V A).toContinuousLinearMap)) +
      ((ContinuousLinearMap.adjoint (V A).toContinuousLinearMap) ∘L
        (T ∘L (U A).toContinuousLinearMap))) (e w)⟫_ℂ =
      ⟪e z, wordOperator A a (e w)⟫_ℂ := by
    rw [ContinuousLinearMap.add_apply, inner_add_right,h1,h2,h3,heq]
  simpa only [inner_e] using hi

end Local

section ConcreteCompression
open scoped InnerProduct
variable (A : Type*)

theorem U_iso :
    ContinuousLinearMap.adjoint (U A).toContinuousLinearMap ∘L
      (U A).toContinuousLinearMap = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (U A).norm_map

theorem V_iso :
    ContinuousLinearMap.adjoint (V A).toContinuousLinearMap ∘L
      (V A).toContinuousLinearMap = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (V A).norm_map

theorem mixed_plus_iso :
    (mixPlus (U A).toContinuousLinearMap (V A).toContinuousLinearMap)† ∘L
      mixPlus (U A).toContinuousLinearMap (V A).toContinuousLinearMap = 1 :=
  mixPlus_adjoint_mul _ _ (U_iso A) (V_iso A) (UV_orthogonal A) (VU_orthogonal A)

theorem mixed_minus_iso :
    (mixMinus (U A).toContinuousLinearMap (V A).toContinuousLinearMap)† ∘L
      mixMinus (U A).toContinuousLinearMap (V A).toContinuousLinearMap = 1 :=
  mixMinus_adjoint_mul _ _ (U_iso A) (V_iso A) (UV_orthogonal A) (VU_orthogonal A)

theorem local_compressions_unital :
    compress (1 : ℓ²(Target A) →L[ℂ] ℓ²(Target A))
      (mixPlus (U A).toContinuousLinearMap (V A).toContinuousLinearMap) = 1 ∧
    compress (1 : ℓ²(Target A) →L[ℂ] ℓ²(Target A))
      (mixMinus (U A).toContinuousLinearMap (V A).toContinuousLinearMap) = 1 :=
  ⟨compress_id _ (mixed_plus_iso A), compress_id _ (mixed_minus_iso A)⟩

theorem local_compressions_contractive (T : ℓ²(Target A) →L[ℂ] ℓ²(Target A)) :
    ‖compress T (mixPlus (U A).toContinuousLinearMap (V A).toContinuousLinearMap)‖ ≤ ‖T‖ ∧
    ‖compress T (mixMinus (U A).toContinuousLinearMap (V A).toContinuousLinearMap)‖ ≤ ‖T‖ :=
  ⟨compress_norm_le _ _ (mixed_plus_iso A), compress_norm_le _ _ (mixed_minus_iso A)⟩

theorem local_difference_norm_le (T : ℓ²(Target A) →L[ℂ] ℓ²(Target A)) :
    ‖compress T (mixPlus (U A).toContinuousLinearMap (V A).toContinuousLinearMap) -
      compress T (mixMinus (U A).toContinuousLinearMap (V A).toContinuousLinearMap)‖ ≤ 2 * ‖T‖ := by
  have h := local_compressions_contractive A T
  exact (norm_sub_le _ _).trans (by linarith [h.1,h.2])

end ConcreteCompression

#print axioms liftEmb_e
#print axioms wordOperator_self_adjoint
#print axioms wordOperator_invol
#print axioms UV_orthogonal
#print axioms VU_orthogonal
#print axioms mixPlus_adjoint_mul
#print axioms mixMinus_adjoint_mul
#print axioms compress_norm_le
#print axioms compress_difference
#print axioms local_substitution
#print axioms local_compressions_unital
#print axioms local_compressions_contractive
#print axioms local_difference_norm_le

end
end QuditLemma61
