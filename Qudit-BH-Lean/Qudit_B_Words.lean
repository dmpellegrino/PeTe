import Qudit_B_Step
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditStep
open Classical QuditLemma61 QuditAmplification QuditTensorTwo QuditHadamard
noncomputable section
local notation "L(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (L(I) →L[ℂ] L(I))
variable {J K : Type} [Fintype J] [Fintype K]
set_option maxHeartbeats 800000

def letter (H : J → Op(K)) : Option J → Op(K)
  | none => 1
  | some j => H j

structure Words (H : J → Op(K)) (d : ℕ) (s : Stage) where
  V : Type
  B : Type
  fv : Fintype V
  fb : Fintype B
  pos : 0 < Fintype.card B
  coord : s.space ≃ (V → K)
  word : s.index × B ↪ (V → Option J)
  wt : ∀ p, (∑ v, if word p v = none then 0 else 1 : ℕ) = d
  coeff : s.index → B → ℝ
  flat : ∀ i b, coeff i b ^ 2 * Fintype.card B = 1
  count : Fintype.card B = Fintype.card J ^ (d*(d-1)/2)
  entry : ∀ i x y, s.family i (e y) x =
    ∑ b, (coeff i b : ℂ) * ∏ v, letter H (word (i,b) v) (e (coord y v)) (coord x v)

attribute [instance] Words.fv Words.fb

def firstWords (H : J → Op(K)) : Words H 1 (initial H) where
  V := Unit
  B := Unit
  fv := inferInstance
  fb := inferInstance
  pos := by simp
  coord := { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
             right_inv := fun f => by funext i; cases i; rfl }
  word := ⟨fun p _ => some p.1, fun x y h =>
    Prod.ext (Option.some.inj (congrFun h ())) (Subsingleton.elim _ _)⟩
  wt := by simp
  coeff := fun _ _ => 1
  flat := by simp
  count := by simp
  entry := by intro i x y; simp [letter,initial]

variable {I B V : Type}

def extendWord (w : I × B ↪ (V → Option J)) :
    (I × J) × (I × B) ↪ (I ⊕ V → Option J) where
  toFun p := Sum.elim (fun i => if i=p.1.1 then some p.1.2 else none) (w p.2)
  inj' := by
    rintro ⟨⟨i,a⟩,u⟩ ⟨⟨j,b⟩,v⟩ h
    have h1 := congrFun h (Sum.inl i)
    simp only [Sum.elim_inl,if_pos rfl] at h1
    have hij : i = j := by
      by_contra hn
      simp [hn] at h1
    subst j
    simp at h1
    exact Prod.ext (Prod.ext rfl h1) (w.injective (funext fun k => congrFun h (Sum.inr k)))

theorem tri (d : ℕ) : (d+1)*((d+1)-1)/2 = d + d*(d-1)/2 := by
  cases d with
  | zero => decide
  | succ n =>
    rw [Nat.add_sub_cancel,Nat.succ_sub_one,
      show (n.succ+1)*n.succ = 2*(n+1)+(n+1)*n by simp only [Nat.succ_eq_add_one]; ring,
      Nat.mul_add_div (by decide : 0 < 2)]

variable {H : J → Op(K)} {s : Stage} {d : ℕ}
def moreWords [Nonempty J] (old : Built H d s) (w : Words H d s)
    (A : s.index → s.index → ℝ) (ha : Flat A) :
    Words H (d+1) (advance H s A) where
  V := s.index ⊕ w.V
  B := s.index × w.B
  fv := inferInstance
  fb := inferInstance
  pos := by
    rw [Fintype.card_prod,size old]
    have hq : 0 < Fintype.card J := Fintype.card_pos
    exact Nat.mul_pos (pow_pos hq _) w.pos
  coord := (Equiv.prodCongr (Equiv.refl _) w.coord).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm
  word := extendWord w.word
  wt := by
    rintro ⟨⟨i,j⟩,p⟩
    rw [Fintype.sum_sum_type]
    simp only [extendWord,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,w.wt]
    rw [add_comm]
    simp
  coeff := fun ij p => A p.1 ij.1 * w.coeff p.1 p.2
  flat := by
    intro ij p
    rw [Fintype.card_prod,Nat.cast_mul]
    exact step_modulus ha (w.flat p.1 p.2) _ _
  count := by rw [Fintype.card_prod,size old,w.count,tri,pow_add]
  entry := by
    rintro ⟨i,j⟩ ⟨x,r⟩ ⟨y,t⟩
    change tensor₂ (site i (H j)) (combine A s.family i) (e (y,t)) (x,r) = _
    rw [tensor₂_coord,site_entry,Fintype.sum_prod_type]
    simp only [combine,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,Complex.real_smul,
      w.entry,Finset.mul_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.prod_sum_type]
    have hl (z : s.index) :
        letter H (if z = i then some j else none) = (if z=i then H j else 1) := by
      split <;> rfl
    simp only [extendWord,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,hl,
      Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Equiv.sumArrowEquivProdArrow]
    change _ = ((A k i : ℂ) * (w.coeff k b : ℂ)) *
      ((∏ z, (if z=i then H j else 1) (e (y z)) (x z)) *
        ∏ z, letter H (w.word (k,b) z) (e (w.coord t z)) (w.coord r z))
    ring

theorem words_exist [Nonempty J] (old : Built H d s) : Nonempty (Words H d s) := by
  induction old with
  | first => exact ⟨firstWords H⟩
  | more old A ha ih => exact ⟨moreWords old ih.some A ha⟩

theorem total_count (old : Built H d s) (w : Words H d s) :
    Fintype.card (s.index × w.B) = Fintype.card J ^ (d*(d+1)/2) := by
  rw [Fintype.card_prod,size old,w.count,← pow_add,← tri d,Nat.add_sub_cancel,
    Nat.mul_comm (d+1) d]

theorem normalized_sq [Nonempty J] (old : Built H d s) (w : Words H d s) (p : s.index × w.B) :
    ((Real.sqrt (Fintype.card s.index))⁻¹ * w.coeff p.1 p.2)^2 *
      (Fintype.card (s.index × w.B) : ℝ) = 1 := by
  have hp : 0 < (Fintype.card s.index : ℝ) := by
    rw [size old]
    exact_mod_cast pow_pos (Fintype.card_pos (α := J)) d
  rw [Fintype.card_prod,Nat.cast_mul,mul_pow,inv_pow,Real.sq_sqrt hp.le,
    mul_mul_mul_comm,inv_mul_cancel₀ hp.ne',w.flat,one_mul]

#print axioms words_exist
#print axioms total_count
#print axioms normalized_sq

def normalized (s : Stage) : Op(s.space) :=
  ∑ i, (Real.sqrt (Fintype.card s.index))⁻¹ • s.family i

omit [Fintype K] in
theorem normalized_entry (w : Words H d s) (x y : s.space) :
    normalized s (e y) x = ∑ p : s.index × w.B,
      (((Real.sqrt (Fintype.card s.index))⁻¹ * w.coeff p.1 p.2 : ℝ) : ℂ) *
        ∏ v, letter H (w.word p v) (e (w.coord y v)) (w.coord x v) := by
  rw [Fintype.sum_prod_type]
  simp only [normalized,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,Complex.real_smul,
    w.entry,Finset.mul_sum,Complex.ofReal_mul,mul_assoc]

theorem normalized_bound [Nonempty K] [Nonempty J] (hs : ∀ j, (H j)† = H j)
    {D : ℝ} (hd : 0 ≤ D) (hl : Bound H D) (old : Built H d s) :
    ‖normalized s‖ ≤ D^d := by
  unfold normalized
  rw [size old]
  exact final_bound H hs hd hl old

#print axioms normalized_entry
#print axioms normalized_bound
end
end QuditStep
