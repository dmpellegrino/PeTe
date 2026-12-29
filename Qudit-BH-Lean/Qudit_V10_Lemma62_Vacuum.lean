/- Concrete vacuum evaluation in the Hilbert-space realization of Lemma 6.1. -/
import Qudit_V10_Lemma62_Stage2
import Qudit_V10_Lemma61_Stage2
import Qudit_V10_WordTrace

open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditVacuum62
open Classical QuditLemma61 QuditLemma61.Stage2 QuditBlockTrace QuditAudit
noncomputable section

local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

variable {ν : Type*} [Fintype ν] {m r : ℕ}
abbrev TensorIndex (ν : Type*) (m : ℕ) := ν → QuditLemma61.Word (Fin m)

def vacuum : TensorIndex ν m := fun _ => ⟨[], trivial⟩

-- Use exactly the finite alphabet Fin m in the actual permutation model.
def siteLetterFin (b : ν → Fin r) (w : BW ν m r) (v : ν) : Option (Fin m) :=
  if (atPos r w (b v)).1 = v then some (atPos r w (b v)).2 else none

@[simp] theorem map_siteLetterFin (b : ν → Fin r) (w : BW ν m r) (v : ν) :
    (siteLetterFin b w v).map Fin.val = siteLetter b w v := by
  unfold siteLetterFin siteLetter
  split <;> rfl

/-- The finite-alphabet word action realizes precisely the push/cancel
    operation of the already verified Nat-labeled vacuum trace model. -/
theorem localSwap_map_val (a : Option (Fin m)) (w : QuditLemma61.Word (Fin m)) :
    (localSwap a w).val.map Fin.val =
    pushLetter (w.val.map Fin.val) (a.map Fin.val) := by
  cases a with
  | none => rfl
  | some a =>
    rcases w with ⟨w,hw⟩
    cases w with
    | nil => rfl
    | cons c rest =>
      by_cases h : a = c
      · subst c
        simp [localSwap,wordSwap,QuditLemma61.push,pushLetter]
      · have h' : a.val ≠ c.val := fun he => h (Fin.ext he)
        simp [localSwap,wordSwap,QuditLemma61.push,pushLetter,h,h']

def S (b : ν → Fin r) (w : BW ν m r) : ℓ²(TensorIndex ν m) →L[ℂ] ℓ²(TensorIndex ν m) :=
    tensorOperator (siteLetterFin b w)

def U (b : ν → Fin r) (w : BW ν m r) := tensorSwap (siteLetterFin b w)

theorem U_val (b : ν → Fin r) (w : BW ν m r) (x : TensorIndex ν m) (v : ν) :
    (U b w x v).val.map Fin.val = pushLetter ((x v).val.map Fin.val) (siteLetter b w v) := by
  change (localSwap (siteLetterFin b w v) (x v)).val.map Fin.val = _
  rw [localSwap_map_val,map_siteLetterFin]

def τ : (ℓ²(TensorIndex ν m) →L[ℂ] ℓ²(TensorIndex ν m)) →ₗ[ℝ] ℝ where
  toFun T := (⟪e vacuum, T (e vacuum)⟫_ℂ).re
  map_add' x y := by simp [inner_add_right]
  map_smul' c x := by simp [inner_smul_right_eq_smul, Complex.smul_re]

theorem τ_eval_basis (T : ℓ²(TensorIndex ν m) →L[ℂ] ℓ²(TensorIndex ν m)) (x : TensorIndex ν m)
    (h : T (e vacuum) = e x) :
    τ T = if vacuum = x then 1 else 0 := by
  change (⟪e vacuum,T (e vacuum)⟫_ℂ).re = _
  rw [h, e_inner]
  split <;> simp

theorem vacuum_eq_iff {x : TensorIndex ν m} :
    vacuum = x ↔ ∀ v, (x v).val.map Fin.val = [] := by
  constructor
  · intro h
    subst x
    intro v
    rfl
  · intro h
    funext v
    apply Subtype.ext
    exact (List.map_eq_nil_iff.mp (h v)).symm

theorem U_two_vacuum (b : ν → Fin r) (w z : BW ν m r) :
    (vacuum : TensorIndex ν m) = U b w (U b z vacuum) ↔ tensorTraceTwo b w z = true := by
  rw [vacuum_eq_iff]
  unfold tensorTraceTwo
  simp only [List.all_eq_true, Finset.mem_toList, Finset.mem_univ, true_implies]
  constructor
  · intro h v
    have h' := h v
    rw [U_val,U_val] at h'
    rw [vacuum2_eq_true]
    have hh : vacuum2 (siteLetter b z v) (siteLetter b w v) = true := List.isEmpty_iff.mpr h'
    exact ((vacuum2_eq_true _ _).mp hh).symm
  · intro h v
    rw [U_val,U_val]
    have hh : vacuum2 (siteLetter b z v) (siteLetter b w v) = true :=
      (vacuum2_eq_true _ _).mpr ((vacuum2_eq_true _ _).mp (h v)).symm
    exact List.isEmpty_iff.mp hh

theorem U_four_vacuum (b : ν → Fin r) (i j l k : BW ν m r) :
    (vacuum : TensorIndex ν m) = U b i (U b j (U b l (U b k vacuum))) ↔
      tensorTrace1 (allSiteQuads b (i,j,l,k)) = true := by
  rw [vacuum_eq_iff]
  unfold tensorTrace1 allSiteQuads
  simp only [List.all_map, List.all_eq_true, Finset.mem_toList, Finset.mem_univ, true_implies]
  constructor
  · intro h v
    have h' := h v
    rw [U_val,U_val,U_val,U_val] at h'
    exact List.isEmpty_iff.mpr h'
  · intro h v
    rw [U_val,U_val,U_val,U_val]
    exact List.isEmpty_iff.mp (h v)

theorem vacuumTrace_two (b : ν → Fin r) (w z : BW ν m r) :
    τ (S b w * S b z) = traceReal (tensorTraceTwo b w z) := by
  rw [τ_eval_basis _ (U b w (U b z vacuum))]
  · simp only [U_two_vacuum]
    cases tensorTraceTwo b w z <;> simp [traceReal]
  · change S b w (S b z (e vacuum)) = _
    simp only [S,U,tensorOperator_e]

theorem vacuumTrace_four (b : ν → Fin r) (i j l k : BW ν m r) :
    τ (S b i * S b j * S b l * S b k) = traceReal (tensorTrace1 (allSiteQuads b (i,j,l,k))) := by
  rw [τ_eval_basis _ (U b i (U b j (U b l (U b k vacuum))))]
  · simp only [U_four_vacuum]
    cases tensorTrace1 (allSiteQuads b (i,j,l,k)) <;> simp [traceReal]
  · change S b i (S b j (S b l (S b k (e vacuum)))) = _
    simp only [S,U,tensorOperator_e]

theorem S_selfadjoint (b : ν → Fin r) (w : BW ν m r) : star (S b w) = S b w := by
  let T := S b w
  have hinv : T ∘L T = 1 := by
    apply clm_ext_e
    intro x
    change S b w (S b w (e x)) = e x
    simp only [S,tensorOperator_e]
    congr 1
    funext v
    exact localSwap_invol _ _
  have hiso : T† ∘L T = 1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).mp
    (fun x => (liftEquiv (U b w)).norm_map x)
  change T† = T
  calc
    T† = T† ∘L (T ∘L T) := by rw [hinv]; rfl
    _ = (T† ∘L T) ∘L T := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = T := by rw [hiso]; rfl

#print axioms localSwap_map_val
#print axioms vacuumTrace_two
#print axioms vacuumTrace_four
#print axioms S_selfadjoint

open QuditTraceBridge
abbrev H (ν : Type*) (m : ℕ) := ℓ²(TensorIndex ν m)
abbrev Op (ν : Type*) (m : ℕ) := H ν m →L[ℂ] H ν m

theorem τ_star_mul (T : Op ν m) : τ (star T * T) = ‖T (e vacuum)‖ ^ 2 := by
  change (⟪e vacuum, (T†) (T (e vacuum))⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp [pow_two, Complex.mul_re]

def F (b : ν → Fin r) (f : BW ν m r → ℝ) : Op ν m :=
    series (pad b (S b)) (pad b f)

theorem F_selfadjoint (b : ν → Fin r) (f : BW ν m r → ℝ) :
    star (F b f) = F b f := by
  apply series_star
  exact pad_selfadjoint b _ (fun w hw => S_selfadjoint b w)

theorem concrete_fourth_estimate (b : ν → Fin r) (f : BW ν m r → ℝ) :
    τ (F b f * F b f * F b f * F b f) ≤
      (3 : ℝ)^r * (τ (star (F b f) * F b f))^2 := by
  exact padded_fourth_estimate τ b (S b) f (fun w hw => S_selfadjoint b w)
    (fun i j _ _ => vacuumTrace_two b i j)
    (fun i j l k _ _ _ _ => vacuumTrace_four b i j l k)

theorem concrete_fourth_norm_estimate (b : ν → Fin r) (f : BW ν m r → ℝ) :
    ‖(F b f * F b f) (e vacuum)‖ ^ 2 ≤ (3 : ℝ)^r * ‖F b f (e vacuum)‖ ^ 4 := by
  have h : star (F b f * F b f) = F b f * F b f := by simp [star_mul, F_selfadjoint]
  have h' : τ (F b f * F b f * F b f * F b f) = ‖(F b f * F b f) (e vacuum)‖ ^ 2 := by
    rw [show F b f * F b f * F b f * F b f =
      star (F b f * F b f) * (F b f * F b f) by rw [h]; noncomm_ring, τ_star_mul]
  rw [← h']
  calc
    _ ≤ _ := concrete_fourth_estimate b f
    _ = _ := by rw [τ_star_mul]; ring

#print axioms τ_star_mul
#print axioms concrete_fourth_estimate
#print axioms concrete_fourth_norm_estimate

section Cyclic
open QuditWordTrace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

theorem opProduct_one (b : ν → Fin r) (i : BW ν m r) :
    opProduct [siteLetterFin b i] = S b i := by
  unfold opProduct S
  rfl

theorem opProduct_three (b : ν → Fin r) (j l k : BW ν m r) :
    opProduct [siteLetterFin b j,siteLetterFin b l,siteLetterFin b k] =
      S b j * S b l * S b k := by
  simp only [opProduct, S]
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem τ_cycle_basis (b : ν → Fin r) (i j l k : BW ν m r) :
    τ (S b i * S b j * S b l * S b k) = τ (S b j * S b l * S b k * S b i) := by
  have h := vacuumLinear_cyclic_products [siteLetterFin b i] [siteLetterFin b j,siteLetterFin b l,siteLetterFin b k]
  rw [opProduct_one, opProduct_three] at h
  have he := congrArg Complex.re h
  change τ (S b i * (S b j * S b l * S b k)) = _ at he
  simpa only [mul_assoc] using he

theorem τ_cycle_padded_basis (b : ν → Fin r) (i j l k : BW ν m r) :
    τ (pad b (S b) i * pad b (S b) j * pad b (S b) l * pad b (S b) k) =
    τ (pad b (S b) j * pad b (S b) l * pad b (S b) k * pad b (S b) i) := by
  by_cases hi : Valid b i <;> by_cases hj : Valid b j <;> by_cases hl : Valid b l <;>
    by_cases hk : Valid b k <;> simp [pad,hi,hj,hl,hk]
  exact τ_cycle_basis b i j l k

theorem τ_cycle_series (b : ν → Fin r) (f g h k : BW ν m r → ℝ) :
    τ (F b f * F b g * F b h * F b k) = τ (F b g * F b h * F b k * F b f) := by
  unfold F
  rw [QuditTraceBridge.trace_four (A := Op ν m) τ, QuditTraceBridge.trace_four (A := Op ν m) τ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  rw [τ_cycle_padded_basis]
  ring

theorem τ_comm_formula (b : ν → Fin r) (f g : BW ν m r → ℝ) :
    τ (star (commutator (F b f) (F b g)) * commutator (F b f) (F b g)) =
    2 * (τ (F b f * F b f * F b g * F b g) - τ (F b f * F b g * F b f * F b g)) := by
  simp only [QuditTraceBridge.commutator, star_sub, star_mul, F_selfadjoint, sub_mul, mul_sub, map_sub]
  have h1 := τ_cycle_series b g f f g
  have h2 := τ_cycle_series b f f g g
  have h3 := τ_cycle_series b g f g f
  simp only [mul_assoc] at h1 h2 h3 ⊢
  rw [h1, h3, ← h2]
  ring

#print axioms τ_cycle_basis
#print axioms τ_cycle_series
#print axioms τ_comm_formula

theorem concrete_comm_expansion (b : ν → Fin r) (f g : BW ν m r → ℝ) :
    τ (star (QuditTraceBridge.commutator (F b f) (F b g)) * QuditTraceBridge.commutator (F b f) (F b g)) =
      2 * (∑ i, ∑ j, ∑ l, ∑ k, pad b f i * pad b f j * pad b g l * pad b g k *
        (τ (pad b (S b) i * pad b (S b) j * pad b (S b) l * pad b (S b) k) -
         τ (pad b (S b) i * pad b (S b) l * pad b (S b) j * pad b (S b) k))) := by
  rw [τ_comm_formula]
  simp only [F, QuditTraceBridge.trace_four (A := Op ν m) τ, Finset.sum_sub_distrib, mul_sub]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

def P (b : ν → Fin r) (v : ν) (f : BW ν m r → ℝ) : Op ν m :=
    series (pad b (S b)) (masked (pad b f) (support b) v)

theorem concrete_comm_majorant (b : ν → Fin r) (f g : BW ν m r → ℝ) :
    τ (star (QuditTraceBridge.commutator (F b f) (F b g)) * QuditTraceBridge.commutator (F b f) (F b g)) ≤
    2 * moment (fun i j l k => QuditFourth.tensorKernel r (i,j,l,k) *
      (∑ v : ν, onAll (support b) v (i,j,l,k))) (fun i => |pad b f i|) (fun i => |pad b f i|)
      (fun i => |pad b g i|) (fun i => |pad b g i|) := by
  rw [concrete_comm_expansion]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold moment
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro l hl
  apply Finset.sum_le_sum
  intro k hk
  let d := τ (pad b (S b) i * pad b (S b) j * pad b (S b) l * pad b (S b) k) -
         τ (pad b (S b) i * pad b (S b) l * pad b (S b) j * pad b (S b) k)
  calc
    _ ≤ |pad b f i * pad b f j * pad b g l * pad b g k * d| := le_abs_self _
    _ = |pad b f i| * |pad b f j| * |pad b g l| * |pad b g k| * |d| := by simp only [abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (padded_trace_diff_control τ b (S b) (fun i j l k _ _ _ _ => vacuumTrace_four b i j l k) i j l k)
      (by positivity)

theorem concrete_commutator_estimate (b : ν → Fin r) (f g : BW ν m r → ℝ) :
    τ (star (QuditTraceBridge.commutator (F b f) (F b g)) * QuditTraceBridge.commutator (F b f) (F b g)) ≤
      2 * (3 : ℝ)^r * ∑ v : ν, τ (star (P b v f) * P b v f) * τ (star (P b v g) * P b v g) := by
  simp_rw [P, padded_trace_orthonormal τ b (S b) _ (fun w hw => S_selfadjoint b w)
    (fun i j _ _ => vacuumTrace_two b i j), pad_masked]
  let f' := pad b f
  let g' := pad b g
  calc
    _ ≤ 2 * moment (fun i j l k => QuditFourth.tensorKernel r (i,j,l,k) *
      (∑ v : ν, onAll (support b) v (i,j,l,k))) (fun i => |f' i|) (fun i => |f' i|)
      (fun i => |g' i|) (fun i => |g' i|) := concrete_comm_majorant b f g
    _ = 2 * ∑ v : ν, ∑ q : QuditFourth.Quad (BW ν m r),
      quadWeight (masked (fun i => |f' i|) (support b) v)
        (masked (fun i => |g' i|) (support b) v) q * QuditFourth.tensorKernel r q := by
      congr 1
      rw [QuditIntegrated62.moment_eq_quad r (fun q : QuditFourth.Quad (BW ν m r) =>
        QuditFourth.tensorKernel r q * (∑ v : ν, onAll (support b) v q)) _ _ _ _]
      rw [← common_site_sum_exchange (QuditFourth.tensorKernel r) (support b)]
      apply Finset.sum_congr rfl
      intro q hq
      unfold quadWeight QuditFourth.wt
      ring
    _ ≤ 2 * ∑ v : ν, (3 : ℝ)^r *
      (∑ i, masked f' (support b) v i ^ 2) * (∑ i, masked g' (support b) v i ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro v hv
      have hf : ∀ i, 0 ≤ masked (fun i => |f' i|) (support b) v i := by
        intro i
        unfold masked
        split <;> positivity
      have hg : ∀ i, 0 ≤ masked (fun i => |g' i|) (support b) v i := by
        intro i
        unfold masked
        split <;> positivity
      have hm := QuditFourth.mixed_pair_moment r _ _ hf hg
      simp_rw [QuditIntegrated62.masked_abs_sq] at hm
      convert hm using 1
      apply Finset.sum_congr rfl
      intro q hq
      unfold quadWeight QuditFourth.wt
      ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring

theorem concrete_commutator_norm_estimate (b : ν → Fin r) (f g : BW ν m r → ℝ) :
    ‖QuditTraceBridge.commutator (F b f) (F b g) (e vacuum)‖ ^ 2 ≤
      2 * (3 : ℝ)^r * ∑ v : ν, ‖P b v f (e vacuum)‖ ^ 2 * ‖P b v g (e vacuum)‖ ^ 2 := by
  have h := concrete_commutator_estimate b f g
  simpa only [τ_star_mul] using h

#print axioms concrete_comm_expansion
#print axioms concrete_comm_majorant
#print axioms concrete_commutator_estimate
#print axioms concrete_commutator_norm_estimate
end Cyclic
end
end QuditVacuum62
