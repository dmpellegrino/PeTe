import Qudit_B_Words
open Classical QuditLemma61 QuditStep QuditAmplification
namespace QuditRefine
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {J A V I : Type} [Fintype V] [Fintype I] {h d : ℕ}

def arity (h : ℕ) (a : Option J) : ℕ := if a = none then 1 else h

def refineLetter (g : J × Fin h ↪ A) :
    (a : Option J) → Fin (arity h a) → Option A
  | none, _ => none
  | some j, k => some (g (j,Fin.cast (by simp [arity]) k))

theorem recover (g : J × Fin h ↪ A) {a b : Option J} {x : Fin (arity h a)}
    {y : Fin (arity h b)} (he : refineLetter g a x = refineLetter g b y) : a = b := by
  cases a <;> cases b <;> simp [refineLetter,g.injective.eq_iff] at he ⊢
  exact he.1

theorem oneInj (g : J × Fin h ↪ A) (a : Option J) : Function.Injective (refineLetter g a) := by
  cases a with
  | none =>
    intro x y _
    have hh : arity h (none : Option J) = 1 := by simp [arity]
    exact Fin.ext (by have h1 := x.isLt; have h2 := y.isLt; omega)
  | some j =>
    intro x y he
    have t := g.injective (Option.some.inj he)
    exact Fin.ext (congrArg (fun p : J × Fin h => p.2.val) t)

abbrev Choices (h : ℕ) (w : V → Option J) := ∀ v, Fin (arity h (w v))
abbrev Items (h : ℕ) (w : I ↪ (V → Option J)) := Σ i : I, Choices h (w i)

def expand (g : J × Fin h ↪ A) (w : I ↪ (V → Option J)) :
    Items h w ↪ (V → Option A) where
  toFun p v := refineLetter g (w p.1 v) (p.2 v)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hi : i = j := w.injective (funext fun v => recover g (congrFun he v))
    subst j
    have ht : x = y := funext fun v => oneInj g (w i v) (congrFun he v)
    rw [ht]

def wt (a : Option J) : ℕ := if a = none then 0 else 1

theorem weight (g : J × Fin h ↪ A) (w : I ↪ (V → Option J))
    (hw : ∀ i, ∑ v, wt (w i v) = d) (p : Items h w) :
    ∑ v, wt (expand g w p v) = d := by
  rw [← hw p.1]
  apply Finset.sum_congr rfl
  intro v _
  suffices ∀ (a : Option J) (b : Fin (arity h a)), wt (refineLetter g a b) = wt a from this _ (p.2 v)
  rintro (_|j) b <;> simp [wt,refineLetter]

theorem item_card (h : ℕ) (w : I ↪ (V → Option J))
    (hw : ∀ i, ∑ v, wt (w i v) = d) :
    Fintype.card (Items h w) = Fintype.card I * h^d := by
  have he (a : Option J) : arity h a = h ^ wt a := by cases a <;> simp [arity,wt]
  simp only [Items,Choices,Fintype.card_sigma,Fintype.card_pi,Fintype.card_fin,he,
    Finset.prod_pow_eq_pow_sum,hw,Finset.sum_const,Finset.card_univ,smul_eq_mul]

local notation "Op(" K ")" => (Sum2 K ℂ →L[ℂ] Sum2 K ℂ)
variable {K : Type}

theorem expand_entry (H : J → Op(K)) (X : Option A → Op(K)) (hX : X none = 1)
    (g : J × Fin h ↪ A) (r : ℝ) (hex : ∀ a, H a = r • ∑ b, X (some (g (a,b))))
    (a : Option J) (x y : K) :
    letter H a (e y) x = (r : ℂ)^wt a *
      ∑ b : Fin (arity h a), X (refineLetter g a b) (e y) x := by
  cases a with
  | none => simp [letter,wt,refineLetter,hX,arity]
  | some a =>
    simp only [letter,hex,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
      lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,Complex.real_smul]
    simp only [show wt (some a) = 1 by simp [wt],pow_one]
    congr 1

theorem expanded_product (H : J → Op(K)) (X : Option A → Op(K)) (hX : X none = 1)
    (g : J × Fin h ↪ A) (r : ℝ) (hex : ∀ a, H a = r • ∑ b, X (some (g (a,b))))
    (w : V → Option J) (hw : ∑ v, wt (w v) = d) (x y : V → K) :
    (∏ v, letter H (w v) (e (y v)) (x v)) = (r:ℂ)^d *
      ∑ b : Choices h w, ∏ v, X (refineLetter g (w v) (b v)) (e (y v)) (x v) := by
  simp_rw [expand_entry H X hX g r hex]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hw,Fintype.prod_sum]

#print axioms expanded_product
#print axioms expand
#print axioms item_card
end
end QuditRefine
