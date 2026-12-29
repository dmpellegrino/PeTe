/- Partial formalization of Qudit_BH_Exponent_V10, Lemmas 5.1, 6.1 and 6.2.
   Lean 4.19.0 / Mathlib v4.19.0. Operator analytic hypotheses remain open. -/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

open scoped BigOperators InnerProductSpace
namespace QuditAudit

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

section Compression
variable {A : Type*} [Ring A]

/-- Exact distributive identity in the difference of the two compressions,
    prior to dividing by two. No commutativity is required. -/
theorem compression_difference (u v U V x : A) :
    (U+V)*x*(u+v) - (U-V)*x*(u-v) =
      U*x*v + V*x*u + U*x*v + V*x*u := by noncomm_ring

end Compression

#print axioms orthogonal_cross_identity
#print axioms four_inner_le_norm_add_sq
#print axioms cross_bound
#print axioms residual_bound
#print axioms projection_coordinate
#print axioms projection_from_conjugation
#print axioms compression_difference
section SignedExpansion
variable {A : Type*} [Ring A]

def signedTerms : List (A × A) → List A
  | [] => [1]
  | (a,b) :: rest =>
      (signedTerms rest).map (fun x => a*x) ++
      (signedTerms rest).map (fun x => (-b)*x)

theorem signedTerms_length (pairs : List (A × A)) :
    (signedTerms pairs).length = 2^pairs.length := by
  induction pairs with
  | nil => simp [signedTerms]
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    simp [signedTerms, ih, pow_succ]
    omega

theorem signedTerms_sum (pairs : List (A × A)) :
    (signedTerms pairs).sum = (pairs.map (fun p => p.1-p.2)).prod := by
  induction pairs with
  | nil => simp [signedTerms]
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    simp only [signedTerms, List.sum_append, List.map_cons, List.prod_cons]
    rw [show ((signedTerms rest).map (fun x => a*x)).sum =
      a*(signedTerms rest).sum by
        simpa using List.sum_map_mul_left (signedTerms rest) id a]
    rw [show ((signedTerms rest).map (fun x => (-b)*x)).sum =
      (-b)*(signedTerms rest).sum by
        simpa using List.sum_map_mul_left (signedTerms rest) id (-b)]
    rw [ih]
    noncomm_ring

end SignedExpansion

#print axioms signedTerms_length
#print axioms signedTerms_sum
end QuditAudit

namespace QuditAudit

def pushLetter (w : List Nat) (a : Option Nat) : List Nat :=
  match a with
  | none => w
  | some k =>
    match w with
    | [] => [k]
    | l :: rest => if k = l then rest else k :: l :: rest

def vacuum4 (a b c d : Option Nat) : Bool :=
  (pushLetter (pushLetter (pushLetter (pushLetter [] a) b) c) d).isEmpty

def hit (a : Option Nat) (k : Nat) : Nat := if a = some k then 1 else 0

def even4 (a b c d : Option Nat) (k : Nat) : Prop :=
  (hit a k + hit b k + hit c k + hit d k) % 2 = 0

theorem count_push (w : List Nat) (a : Option Nat) (k : Nat) :
    (pushLetter w a).count k % 2 = (w.count k + hit a k) % 2 := by
  cases a with
  | none => simp [pushLetter,hit]
  | some a =>
    cases w with
    | nil => simp [pushLetter,hit,List.count_cons, beq_iff_eq]
    | cons l w =>
      by_cases h : a = l
      · subst l
        by_cases ha : a = k <;> simp [pushLetter,hit,List.count_cons,beq_iff_eq,ha] <;> omega
      · simp [pushLetter, h, hit, List.count_cons,beq_iff_eq]

theorem vacuum4_even (a b c d : Option Nat) (k : Nat)
    (h : vacuum4 a b c d = true) : even4 a b c d k := by
  unfold vacuum4 at h
  have hh : pushLetter (pushLetter (pushLetter (pushLetter [] a) b) c) d = [] := List.isEmpty_iff.mp h
  have h1 := count_push [] a k
  have h2 := count_push (pushLetter [] a) b k
  have h3 := count_push (pushLetter (pushLetter [] a) b) c k
  have h4 := count_push (pushLetter (pushLetter (pushLetter [] a) b) c) d k
  rw [hh] at h4
  simp at h1 h4
  unfold even4
  omega

def active (a : Option Nat) : Nat := if a = none then 0 else 1

theorem length_push (w : List Nat) (a : Option Nat) :
    (pushLetter w a).length % 2 = (w.length + active a) % 2 := by
  cases a with
  | none => simp [pushLetter,active]
  | some a =>
    cases w with
    | nil => simp [pushLetter,active]
    | cons l w =>
      by_cases h : a = l <;> simp [pushLetter,active,h] <;> omega

theorem vacuum4_length (a b c d : Option Nat)
    (h : vacuum4 a b c d = true) :
    (active a + active b + active c + active d) % 2 = 0 := by
  unfold vacuum4 at h
  have hh : pushLetter (pushLetter (pushLetter (pushLetter [] a) b) c) d = [] := List.isEmpty_iff.mp h
  have h1 := length_push [] a
  have h2 := length_push (pushLetter [] a) b
  have h3 := length_push (pushLetter (pushLetter [] a) b) c
  have h4 := length_push (pushLetter (pushLetter (pushLetter [] a) b) c) d
  rw [hh] at h4
  simp at h1 h4
  omega

theorem odd_vacuum4 (a b c d : Option Nat)
    (h : (active a + active b + active c + active d) % 2 = 1) :
    vacuum4 a b c d = false := by
  cases ht : vacuum4 a b c d
  · rfl
  · have := vacuum4_length _ _ _ _ ht
    omega

theorem odd_swap (a b c d : Option Nat)
    (h : (active a + active b + active c + active d) % 2 = 1) :
    vacuum4 a b c d = vacuum4 a c b d := by
  rw [odd_vacuum4 a b c d h, odd_vacuum4 a c b d (by omega)]

theorem vacuum4_swap (a b c d : Option Nat)
    (h : a = none ∨ b = none ∨ c = none ∨ d = none) :
    vacuum4 a b c d = vacuum4 a c b d := by
  cases a <;> cases b <;> cases c <;> cases d
  all_goals try rfl
  case none.some.some.none b c =>
    by_cases hbc : b = c <;> simp [vacuum4, pushLetter, hbc, eq_comm]
  case some.some.some.some => simp at h
  all_goals exact odd_swap _ _ _ _ (by simp [active])

end QuditAudit

namespace QuditAudit
structure LocalQuad where
  a : Option Nat
  b : Option Nat
  c : Option Nat
  d : Option Nat

def LocalQuad.trace1 (q : LocalQuad) : Bool :=
  vacuum4 q.d q.c q.b q.a

def LocalQuad.trace2 (q : LocalQuad) : Bool :=
  vacuum4 q.d q.b q.c q.a

def LocalQuad.common (q : LocalQuad) : Prop :=
  q.a ≠ none ∧ q.b ≠ none ∧ q.c ≠ none ∧ q.d ≠ none

def LocalQuad.parity (q : LocalQuad) : Prop :=
  ∀ k, even4 q.d q.c q.b q.a k

theorem local_trace1_parity (q : LocalQuad) (h : q.trace1 = true) : q.parity := by
  intro k
  exact vacuum4_even _ _ _ _ k h

theorem local_trace2_parity (q : LocalQuad) (h : q.trace2 = true) : q.parity := by
  intro k
  have h' := vacuum4_even q.d q.b q.c q.a k h
  unfold even4 at h' ⊢
  omega

theorem local_difference_common (q : LocalQuad) (h : q.trace1 ≠ q.trace2) : q.common := by
  unfold LocalQuad.common
  by_cases ha : q.a = none
  · exact False.elim (h (vacuum4_swap _ _ _ _ (Or.inr (Or.inr (Or.inr ha)))))
  by_cases hb : q.b = none
  · exact False.elim (h (vacuum4_swap _ _ _ _ (Or.inr (Or.inr (Or.inl hb)))))
  by_cases hc : q.c = none
  · exact False.elim (h (vacuum4_swap _ _ _ _ (Or.inr (Or.inl hc))))
  by_cases hd : q.d = none
  · exact False.elim (h (vacuum4_swap _ _ _ _ (Or.inl hd)))
  exact ⟨ha,hb,hc,hd⟩

def tensorTrace1 (qs : List LocalQuad) : Bool := qs.all LocalQuad.trace1
def tensorTrace2 (qs : List LocalQuad) : Bool := qs.all LocalQuad.trace2

theorem tensor_trace1_parity (qs : List LocalQuad) (h : tensorTrace1 qs = true) :
    ∀ q ∈ qs, q.parity := by
  intro q hq
  exact local_trace1_parity q (List.all_eq_true.mp h q hq)

theorem tensor_trace2_parity (qs : List LocalQuad) (h : tensorTrace2 qs = true) :
    ∀ q ∈ qs, q.parity := by
  intro q hq
  exact local_trace2_parity q (List.all_eq_true.mp h q hq)

theorem tensor_difference_common (qs : List LocalQuad)
    (h : tensorTrace1 qs ≠ tensorTrace2 qs) : ∃ q ∈ qs, q.common := by
  induction qs with
  | nil => exact False.elim (h rfl)
  | cons q qs ih =>
    by_cases hc : q.trace1 = q.trace2
    · have ht : tensorTrace1 qs ≠ tensorTrace2 qs := by
        intro he
        apply h
        change (q.trace1 && tensorTrace1 qs) = (q.trace2 && tensorTrace2 qs)
        rw [hc, he]
      obtain ⟨v,hv,hc'⟩ := ih ht
      exact ⟨v, List.mem_cons_of_mem q hv,hc'⟩
    · exact ⟨q, List.mem_cons_self,local_difference_common q hc⟩

theorem tensor_difference_parity (qs : List LocalQuad)
    (h : tensorTrace1 qs ≠ tensorTrace2 qs) : ∀ q ∈ qs, q.parity := by
  cases h₁ : tensorTrace1 qs <;> cases h₂ : tensorTrace2 qs
  · exact False.elim (h (h₁.trans h₂.symm))
  · exact tensor_trace2_parity qs h₂
  · exact tensor_trace1_parity qs h₁
  · exact False.elim (h (h₁.trans h₂.symm))

#print axioms vacuum4_even
#print axioms vacuum4_swap
#print axioms tensor_difference_common
#print axioms tensor_difference_parity
end QuditAudit

namespace QuditAudit

def Reduced : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: w => a ≠ b ∧ Reduced (b :: w)

def create (a : Nat) (w : List Nat) : Option (List Nat) :=
  match w with
  | [] => some [a]
  | b :: _ => if a = b then none else some (a :: w)

def annihilate (a : Nat) (w : List Nat) : Option (List Nat) :=
  match w with
  | [] => none
  | b :: rest => if a = b then some rest else none

theorem create_annihilate_partition (a : Nat) (w : List Nat) :
    (create a w = some (pushLetter w (some a)) ∧ annihilate a w = none) ∨
    (create a w = none ∧ annihilate a w = some (pushLetter w (some a))) := by
  cases w with
  | nil => simp [create, annihilate, pushLetter]
  | cons b rest =>
    by_cases h : a = b <;> simp [create,annihilate,pushLetter,h]

theorem push_reduced (a : Nat) (w : List Nat) (h : Reduced w) :
    Reduced (pushLetter w (some a)) := by
  cases w with
  | nil => trivial
  | cons b w =>
    by_cases ha : a = b
    · subst b
      simp [pushLetter]
      cases w <;> simp [Reduced] at h ⊢
      exact h.2
    · simp [pushLetter, ha, Reduced, h]

theorem push_involution (a : Nat) (w : List Nat) (h : Reduced w) :
    pushLetter (pushLetter w (some a)) (some a) = w := by
  cases w with
  | nil => simp [pushLetter]
  | cons b w =>
    by_cases ha : a = b
    · subst b
      cases w with
      | nil => simp [pushLetter]
      | cons c rest =>
        have hab : a ≠ c := (show Reduced (a :: c :: rest) from h).1
        simp [pushLetter,hab]
    · simp [pushLetter,ha]

theorem creation_adjoint_support (a : Nat) (w z : List Nat)
    (hw : Reduced w) (hz : Reduced z) :
    create a w = some z ↔ annihilate a z = some w := by
  cases w with
  | nil =>
    cases z with
    | nil => simp [create,annihilate]
    | cons b rest =>
      by_cases h : a = b <;> simp_all [create,annihilate]
  | cons c rest =>
    cases z with
    | nil => simp [create,annihilate]
    | cons b zs =>
      by_cases hab : a = b <;> by_cases hac : a = c <;>
        simp_all [create,annihilate,Reduced]
      · intro h
        subst zs
        exact hz.1 rfl
      · exact eq_comm

#print axioms create_annihilate_partition
#print axioms push_reduced
#print axioms push_involution
#print axioms creation_adjoint_support
end QuditAudit

namespace QuditAudit

/-- The full pointwise Boolean implication used to sum the fourth-order
    trace differences: if the two traces differ, all local letters
    occur with even multiplicity and there is a common site. -/
theorem trace_difference_control (qs : List LocalQuad) :
    tensorTrace1 qs ≠ tensorTrace2 qs →
      (∀ q ∈ qs, q.parity) ∧ (∃ q ∈ qs, q.common) := by
  intro h
  exact ⟨tensor_difference_parity qs h, tensor_difference_common qs h⟩

#print axioms trace_difference_control
end QuditAudit


namespace QuditAudit
open scoped BigOperators
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Nonnegative integer count of sites present in all four tensors. -/
noncomputable def commonCount (qs : List LocalQuad) : ℕ := by
  classical
  exact (qs.filter (fun q => decide q.common)).length

theorem commonCount_pos (qs : List LocalQuad)
    (h : ∃ q ∈ qs, q.common) : 0 < commonCount qs := by
  classical
  obtain ⟨q,hq,hc⟩ := h
  have hm : q ∈ qs.filter (fun q => decide q.common) := by
    simp [hq,hc]
  unfold commonCount
  exact List.length_pos_of_mem hm

def traceReal (b : Bool) : ℝ := if b then 1 else 0

/-- The exact pointwise estimate used before the sum in Lemma 6.2.
    The parity indicator is the expectation of the four sign products
    in the manuscript; that identification still needs formalization. -/
theorem trace_difference_bound (qs : List LocalQuad) :
    |traceReal (tensorTrace1 qs) - traceReal (tensorTrace2 qs)| ≤
      (if (∀ q ∈ qs, q.parity) then 1 else 0 : ℝ) * commonCount qs := by
  classical
  by_cases h : tensorTrace1 qs = tensorTrace2 qs
  · rw [h,sub_self,abs_zero]
    split <;> positivity
  · obtain ⟨hp,hc⟩ := trace_difference_control qs h
    rw [if_pos hp,one_mul]
    have hpos : (1 : ℝ) ≤ commonCount qs := by exact_mod_cast commonCount_pos qs hc
    cases h₁ : tensorTrace1 qs <;> cases h₂ : tensorTrace2 qs <;>
      simp_all [traceReal]

/-- Summing the pointwise bound with nonnegative coefficient weights
    accounts for multiple common sites without losing any extra
    dimension-dependent factor. -/
theorem weighted_trace_difference
    {ι : Type*} (s : Finset ι) (words : ι → List LocalQuad)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * |traceReal (tensorTrace1 (words i)) -
      traceReal (tensorTrace2 (words i))|) ≤
    ∑ i ∈ s, w i * (if (∀ q ∈ words i, q.parity) then 1 else 0 : ℝ) *
      commonCount (words i) := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (trace_difference_bound (words i)) (hw i hi)

#print axioms commonCount_pos
#print axioms trace_difference_bound
#print axioms weighted_trace_difference
end QuditAudit

namespace QuditAudit
open scoped BigOperators

/-- Normalization and signed marginal of the refined family in
    Lemma 5.1. Positivity and the functional calculus identity are
    separate analytic obligations. -/
theorem replacement_normalization
    {A ι : Type*} [Ring A] (s : Finset ι)
    (M : ι → A) (Tp Tm : A)
    (hM : ∑ j ∈ s, M j = 1)
    (hT : Tp*Tp + Tm*Tm = 1) :
    (∑ j ∈ s, (Tp * M j * Tp + Tm * M j * Tm)) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, hM]
  simpa using hT

theorem replacement_signed_marginal
    {A ι : Type*} [Ring A] (s : Finset ι)
    (M : ι → A) (Tp Tm : A)
    (hM : ∑ j ∈ s, M j = 1) :
    (∑ j ∈ s, (Tp * M j * Tp - Tm * M j * Tm)) =
       Tp*Tp - Tm*Tm := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, hM]
  simp

/-- The uniform triangle estimate used in Lemma 6.1. -/
theorem norm_sum_le_card_mul {A : Type*} [NormedAddCommGroup A]
    (xs : List A) (M : ℝ) (h : ∀ x ∈ xs, ‖x‖ ≤ M) :
    ‖xs.sum‖ ≤ (xs.length : ℝ) * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      ‖x + xs.sum‖ ≤ ‖x‖ + ‖xs.sum‖ := norm_add_le _ _
      _ ≤ M + (xs.length : ℝ)*M := add_le_add hx ht
      _ = ((xs.length : ℝ)+1)*M := by ring

#print axioms replacement_normalization
#print axioms replacement_signed_marginal
#print axioms norm_sum_le_card_mul
end QuditAudit
