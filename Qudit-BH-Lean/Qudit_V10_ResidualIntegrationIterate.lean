/- Iterated independent evaluations on disjoint blocks, with weighted
   average carried through using the certified one-block theorem. -/
import Qudit_V10_ResidualIntegrationTensor

open scoped BigOperators InnerProductSpace
open Finset
namespace QuditResidualIntegration
noncomputable section
open Classical QuditAmplification QuditLemma61 QuditMatrixLeft
open QuditExponentAveraging
attribute [local instance 10000] decEqUniform
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

universe uV uK
variable {V : Type uV} {κ : Type uK} {J G : Type*} [Fintype V] [Fintype κ] [Nonempty κ] [Fintype J] [Fintype G]

abbrev Signs (E : Finset V) (κ : Type*) := ((↥E×κ) → Bool) × ((↥E×κ) → Bool)

def Prefix (E : ℕ → Finset V) (κ : Type uK) : ℕ → Type (max uV uK)
  | 0 => PUnit
  | k+1 => Prefix E κ k × Signs (E k) κ

instance prefixFintype (E : ℕ → Finset V) : ∀ k, Fintype (Prefix E κ k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k+1 => by
    change Fintype (Prefix E κ k × Signs (E k) κ)
    letI := prefixFintype E k
    infer_instance

instance prefixNonempty (E : ℕ → Finset V) : ∀ k, Nonempty (Prefix E κ k)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | k+1 => by
    change Nonempty (Prefix E κ k × Signs (E k) κ)
    letI := prefixNonempty E k
    infer_instance

/-- Successive evaluated blocks are replaced by identities. -/
def factorsAfter (E : ℕ → Finset V) (X : J→V→ROp (κ)) : ℕ→J→V→ROp (κ)
  | 0 => X
  | k+1 => replaceBlock (E k) (factorsAfter E X k)

def coeffAfter (E : ℕ→Finset V) (X : J→V→ROp (κ)) (v : ∀ k, J→↥(E k))
    (a : J→ℂ) : (k : ℕ) → Prefix E κ k → J→ℂ
  | 0, _ => a
  | k+1, p => evalCoeff (E k) (factorsAfter E X k) (coeffAfter E X v a k p.1)
      (v k) p.2.1 p.2.2

def opAfter (E : ℕ→Finset V) (X : J→V→ROp (κ)) (v : ∀ k, J→↥(E k))
    (a : J→ℂ) (k : ℕ) (p : Prefix E κ k) : ROp (V→κ) :=
  polynomial (factorsAfter E X k) (coeffAfter E X v a k p)

theorem factorsAfter_unchanged (E : ℕ→Finset V) (X : J→V→ROp (κ)) (i : J) (w : V)
    (k : ℕ) (h : ∀ l < k, w ∉ E l) : factorsAfter E X k i w = X i w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if w ∈ E k then 1 else factorsAfter E X k i w) = _
    rw [if_neg (h k (Nat.lt_succ_self k))]
    exact ih (fun l hl => h l (Nat.lt_trans hl (Nat.lt_succ_self k)))

theorem factorsAfter_identity (E : ℕ→Finset V) (X : J→V→ROp (κ)) (i : J) (w : V)
    (k : ℕ) (h : ∃ l < k, w ∈ E l) : factorsAfter E X k i w = 1 := by
  induction k with
  | zero => obtain ⟨l,hl,_⟩ := h; exact False.elim (Nat.not_lt_zero l hl)
  | succ k ih =>
    change (if w ∈ E k then 1 else factorsAfter E X k i w) = _
    by_cases hh : w ∈ E k
    · simp [hh]
    · rw [if_neg hh]
      obtain ⟨l,hl,hw⟩ := h
      exact ih ⟨l, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hl) (fun he => hh (he ▸ hw)), hw⟩

theorem after_step (E : ℕ→Finset V) (X : J→V→ROp (κ)) (v : ∀ k, J→↥(E k))
    (a : J→ℂ) (k : ℕ) (p : Prefix E κ k)
    (hd : ∀ l < k, Disjoint (E l) (E k))
    (h : ∀ i (w : ↥(E k)), w ≠ v k i → X i w = 1)
    (htr : ∀ i, QuditLocalHS.normalizedTrace (X i (v k i)) = 0) :
    (∀ t : Signs (E k) κ,
      ‖opAfter E X v a (k+1) (p,t)‖ ≤
        (4 * Real.sqrt (Fintype.card κ : ℝ)) * ‖opAfter E X v a k p‖) ∧
    ‖matrixHS (opAfter E X v a k p)‖ / 3 ≤
      avg (fun t : Signs (E k) κ => ‖matrixHS (opAfter E X v a (k+1) (p,t))‖) := by
  have he (i : J) (w : ↥(E k)) : factorsAfter E X k i w = X i w :=
    factorsAfter_unchanged E X i w k (fun l hl hw => Finset.disjoint_left.mp (hd l hl) hw w.property)
  have hb := one_block_ambient (E k) (factorsAfter E X k) (coeffAfter E X v a k p) (v k)
    (fun i w hw => (he i w).trans (h i w hw)) (fun i => by rw [he]; exact htr i)
  constructor
  · intro t
    exact hb.1 t.1 t.2
  · rw [avg_prod]
    simp_rw [avg, ← Fintype.expect_eq_sum_div_card]
    convert hb.2 using 1
    all_goals first
      | rfl
      | (congr 1; all_goals first | exact Subsingleton.elim _ _ | (funext i; congr 1; all_goals first | exact Subsingleton.elim _ _ | rfl))

/-- Iteration on an actual coefficient expansion, with no assumptions on
    the norms or moments of intermediate operators. -/
theorem iterate_ambient (E : ℕ→Finset V) (X : J→V→ROp (κ)) (v : ∀ k, J→↥(E k))
    (a : J→ℂ) (j : ℕ)
    (hd : ∀ k < j, ∀ l < k, Disjoint (E l) (E k))
    (h : ∀ k < j, ∀ i (w : ↥(E k)), w ≠ v k i → X i w = 1)
    (htr : ∀ k < j, ∀ i, QuditLocalHS.normalizedTrace (X i (v k i)) = 0) :
    (∀ p : Prefix E κ j,
      ‖opAfter E X v a j p‖ ≤
        (4 * Real.sqrt (Fintype.card κ : ℝ))^j * ‖polynomial X a‖) ∧
    ‖matrixHS (polynomial X a)‖ / (3:ℝ)^j ≤
      avg (fun p : Prefix E κ j => ‖matrixHS (opAfter E X v a j p)‖) := by
  induction j with
  | zero =>
    constructor
    · intro p
      simp [opAfter,coeffAfter,factorsAfter]
    · simp only [pow_zero,div_one]
      change ‖matrixHS (polynomial X a)‖ ≤ avg (fun _ : Prefix E κ 0 => ‖matrixHS (polynomial X a)‖)
      rw [avg_const]
  | succ j ih =>
    obtain ⟨ih1,ih2⟩ := ih (fun k hk => hd k (Nat.lt_trans hk (Nat.lt_succ_self j)))
      (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self j))) (fun k hk => htr k (Nat.lt_trans hk (Nat.lt_succ_self j)))
    have hs := fun p => after_step E X v a j p
      (hd j (Nat.lt_succ_self j)) (h j (Nat.lt_succ_self j)) (htr j (Nat.lt_succ_self j))
    constructor
    · intro p
      have hh := (hs p.1).1 p.2
      refine hh.trans ?_
      calc
        _ ≤ (4 * Real.sqrt (Fintype.card κ : ℝ)) *
          ((4 * Real.sqrt (Fintype.card κ : ℝ))^j * ‖polynomial X a‖) :=
          mul_le_mul_of_nonneg_left (ih1 p.1) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    · have hh := avg_one_step (fun p : Prefix E κ j => ‖matrixHS (opAfter E X v a j p)‖)
        (fun p : Prefix E κ j × Signs (E j) κ =>
          ‖matrixHS (opAfter E X v a (j+1) p)‖)
        (fun p => (hs p).2)
      calc
        _ = (‖matrixHS (polynomial X a)‖ / (3:ℝ)^j) / 3 := by rw [pow_succ,div_div]
        _ ≤ avg (fun p : Prefix E κ j => ‖matrixHS (opAfter E X v a j p)‖) / 3 :=
          div_le_div_of_nonneg_right ih2 (by norm_num)
        _ ≤ _ := by
          convert hh using 1 <;> congr 1 <;> apply Subsingleton.elim

/-- Restricting the initial array to a fixed fibre commutes with every
    evaluation. This is the step identifying the manuscript's F_k with
    the corresponding support components after evaluation. -/
def maskCoeff (g : J→G) (t : G) (a : J→ℂ) : J→ℂ :=
  fun i => if g i = t then a i else 0

theorem after_mask (E : ℕ→Finset V) (X : J→V→ROp (κ)) (v : ∀ k,J→↥(E k))
    (a : J→ℂ) (g : J→G) (t : G) (k : ℕ) (p : Prefix E κ k) :
    coeffAfter E X v (maskCoeff g t a) k p =
      maskCoeff g t (coeffAfter E X v a k p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change evalCoeff (E k) (factorsAfter E X k) (coeffAfter E X v (maskCoeff g t a) k p.1)
      (v k) p.2.1 p.2.2 = _
    rw [ih p.1]
    funext i
    by_cases he : g i = t <;> simp [evalCoeff,maskCoeff,coeffAfter,he]

/-- For a fixed family of evaluated blocks, every fibre estimate follows
    from Lemma 3.1 and iteration. The only upper premise is precisely
    the weighted operator theorem for the resulting degree. -/
theorem weighted_iterated (E : ℕ→Finset V) (X : J→V→ROp (κ)) (v : ∀ k,J→↥(E k))
    (a : J→ℂ) (j : ℕ)
    (hd : ∀ k < j, ∀ l < k, Disjoint (E l) (E k))
    (h : ∀ k < j, ∀ i (w : ↥(E k)), w ≠ v k i → X i w = 1)
    (htr : ∀ k < j, ∀ i, QuditLocalHS.normalizedTrace (X i (v k i)) = 0)
    (g : J→G) (w : G→ℝ) (hw : ∀ t, 0≤w t) (C : ℝ) (hC : 0 ≤ C)
    (hweighted : ∀ p : Prefix E κ j,
      (∑ t, w t * ‖matrixHS (polynomial (factorsAfter E X j)
        (maskCoeff g t (coeffAfter E X v a j p)))‖) ≤ C * ‖opAfter E X v a j p‖) :
    (∑ t, w t * ‖matrixHS (polynomial X (maskCoeff g t a))‖) ≤
      (3:ℝ)^j * C * (4 * Real.sqrt (Fintype.card κ : ℝ))^j * ‖polynomial X a‖ := by
  let n := fun t (p : Prefix E κ j) =>
    ‖matrixHS (polynomial (factorsAfter E X j) (maskCoeff g t (coeffAfter E X v a j p)))‖
  have hcomp (t : G) : ‖matrixHS (polynomial X (maskCoeff g t a))‖ / (3:ℝ)^j ≤ avg (n t) := by
    have h' := (iterate_ambient E X v (maskCoeff g t a) j hd h htr).2
    simpa only [opAfter,after_mask,n] using h'
  have hops := (iterate_ambient E X v a j hd h htr).1
  have hw' (p : Prefix E κ j) : (∑ t, w t * n t p) ≤
      C * ((4 * Real.sqrt (Fintype.card κ : ℝ))^j * ‖polynomial X a‖) :=
    (hweighted p).trans (mul_le_mul_of_nonneg_left (hops p) hC)
  have hh := weighted_avg _ w hw n j _ hcomp hw'
  exact hh.trans_eq (by ring)

#print axioms iterate_ambient
#print axioms weighted_iterated
end
end QuditResidualIntegration
