import LPChunks.GraphComponents
import Mathlib

open scoped BigOperators

namespace PTGraphs

/-- The entropy cost is additive when the occurrences are split between
two disjoint subrecords, with profiles added coordinatewise. -/
theorem profile_cost_add {J : Type*} [Fintype J]
    (nu mu : J → ℕ) (L : J → ℝ) :
    (∑ j, ((nu j + mu j : ℕ) : ℝ)*L j) =
      (∑ j, (nu j : ℝ)*L j) + ∑ j, (mu j : ℝ)*L j := by
  simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]

/-- Multiplying two exponential counts adds their entropy costs. -/
theorem profile_count_mul (a b C A B : ℝ)
    (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ Real.exp (C*A)) (hB : b ≤ Real.exp (C*B)) :
    a*b ≤ Real.exp (C*(A+B)) := by
  calc
    _ ≤ Real.exp (C*A)*Real.exp (C*B) :=
      mul_le_mul hA hB hb (Real.exp_nonneg _)
    _ = _ := by rw [mul_add, Real.exp_add]

/-- A single intersection-address factor can be charged to the
nonempty child profile once its entropy cost dominates the charge. -/
theorem profile_attachment_cost (R N A B C : ℝ)
    (_hR0 : 0 ≤ R) (hN0 : 0 ≤ N)
    (hR : R ≤ Real.exp A) (hN : N ≤ Real.exp (C*B))
    (hcost : A ≤ B) :
    R*N ≤ Real.exp ((C+1)*B) := by
  calc
    _ ≤ Real.exp A * Real.exp (C*B) :=
      mul_le_mul hR hN hN0 (Real.exp_nonneg _)
    _ = Real.exp (A+C*B) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((C+1)*B) := by
      apply Real.exp_le_exp.mpr
      linarith only [hcost]

/-- The nonnegative profile cost dominates the charge of any layer
which contributes at least one occurrence. -/
theorem profile_cost_dominates {J : Type*} [Fintype J]
    (nu : J → ℕ) (L : J → ℝ) (i : J)
    (hL : ∀ j, 0 ≤ L j) (hi : 1 ≤ nu i) :
    L i ≤ ∑ j, (nu j : ℝ)*L j := by
  classical
  have hi' : (1 : ℝ) ≤ (nu i : ℝ) := by exact_mod_cast hi
  calc
    L i = 1*L i := by ring
    _ ≤ (nu i : ℝ)*L i := mul_le_mul_of_nonneg_right hi' (hL i)
    _ ≤ ∑ j, (nu j : ℝ)*L j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hL j))
        (Finset.mem_univ i)

/-- A fixed-profile local entropy estimate gives the global estimate
by summing over all possible addresses of a nonempty support. -/
theorem profile_global_entropy {I R : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq R]
    (records : Finset R) (localRecords : I → Finset R) (E : ℝ)
    (hcover : ∀ r ∈ records, ∃ i, r ∈ localRecords i)
    (hlocal : ∀ i, ((localRecords i).card : ℝ) ≤ Real.exp E) :
    (records.card : ℝ) ≤ (Fintype.card I : ℝ)*Real.exp E := by
  have hsub : records ⊆ Finset.univ.biUnion localRecords := by
    intro r hr
    obtain ⟨i, hi⟩ := hcover r hr
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hc : records.card ≤ ∑ i : I, (localRecords i).card :=
    (Finset.card_le_card hsub).trans
      (layer_union_card Finset.univ localRecords
        (fun i => (localRecords i).card) (fun _ _ => le_rfl))
  have hc' : (records.card : ℝ) ≤ ∑ i : I, ((localRecords i).card : ℝ) := by
    exact_mod_cast hc
  calc
    _ ≤ _ := hc'
    _ ≤ ∑ _i : I, Real.exp E := Finset.sum_le_sum (fun i _ => hlocal i)
    _ = _ := by simp

#print axioms profile_cost_add
#print axioms profile_count_mul
#print axioms profile_attachment_cost
#print axioms profile_cost_dominates
#print axioms profile_global_entropy


/-- Imported proof from Eduardo Teixeira's BH formalization,
criticalPoweredUpper.lean, summable_and_tsum_pi_prod_eq_pow.
Only Mathlib dependencies are retained. -/
theorem summable_and_tsum_pi_prod_eq_pow {ι : Type} [Fintype ι]
    (f : ℕ → ℝ) (hf : Summable f) :
    Summable (fun a : ι → ℕ => ∏ i, f (a i)) ∧
      (∑' a : ι → ℕ, ∏ i, f (a i)) = (∑' j : ℕ, f j) ^ Fintype.card ι := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], Prop := fun ι _ =>
    Summable (fun a : ι → ℕ => ∏ i, f (a i)) ∧
      (∑' a : ι → ℕ, ∏ i, f (a i)) = (∑' j : ℕ, f j) ^ Fintype.card ι
  change P ι
  refine Fintype.induction_empty_option (P := P) ?_ ?_ ?_ ι
  · intro α β instβ e ih
    letI : Fintype α := Fintype.ofEquiv β e.symm
    dsimp [P] at ih ⊢
    let E : (β → ℕ) ≃ (α → ℕ) := Equiv.piCongrLeft (fun _ => ℕ) e.symm
    have hfun : (fun a : β → ℕ => ∏ i, f (a i)) =
        (fun a : α → ℕ => ∏ i, f (a i)) ∘ E := by
      funext a
      simp only [Function.comp_apply]
      symm
      apply Fintype.prod_equiv e
      intro i
      rw [Equiv.piCongrLeft_apply]
      simp
    constructor
    · rw [hfun]
      exact ih.1.comp_injective E.injective
    · rw [← Fintype.card_congr e, hfun]
      change (∑' c : β → ℕ, (fun a : α → ℕ => ∏ i, f (a i)) (E c)) = _
      rw [Equiv.tsum_eq E (fun a : α → ℕ => ∏ i, f (a i)), ih.2]
  · dsimp [P]
    letI : Finite (PEmpty → ℕ) :=
      Finite.of_injective (fun _ => PUnit.unit) (fun _ _ _ => Subsingleton.elim _ _)
    constructor
    · exact Summable.of_finite
    · simp
  · intro α _ ih
    dsimp [P] at ih ⊢
    let E : (Option α → ℕ) ≃ (ℕ × (α → ℕ)) := Equiv.piOptionEquivProd
    have hfun : (fun a : Option α → ℕ => ∏ i, f (a i)) =
        (fun p : ℕ × (α → ℕ) => f p.1 * ∏ i, f (p.2 i)) ∘ E := by
      funext a
      simp [E]
    let g : (α → ℕ) → ℝ := fun a => ∏ i, f (a i)
    have hs : Summable (fun p : ℕ × (α → ℕ) => f p.1 * g p.2) := by
      exact summable_mul_of_summable_norm hf.norm ih.1.norm
    have hmul : HasSum (fun p : ℕ × (α → ℕ) => f p.1 * g p.2)
        ((∑' j, f j) * ∑' a, g a) := hf.hasSum.mul ih.1.hasSum hs
    constructor
    · rw [hfun]
      exact hmul.summable.comp_injective E.injective
    · rw [hfun]
      change (∑' c : Option α → ℕ, (fun p : ℕ × (α → ℕ) => f p.1 * g p.2) (E c)) = _
      rw [Equiv.tsum_eq E (fun p : ℕ × (α → ℕ) => f p.1 * g p.2), hmul.tsum_eq, ih.2]
      simp [pow_succ']

/-- A finite collection of profiles is bounded by the entire
product series. This is the entropy summation bridge. -/
theorem finite_profile_product_bound {ι : Type} [Fintype ι]
    (f : ℕ → ℝ) (hf : Summable f) (h0 : ∀ n, 0 ≤ f n)
    (S : Finset (ι → ℕ)) :
    (∑ a ∈ S, ∏ i, f (a i)) ≤ (∑' n, f n) ^ Fintype.card ι := by
  have h := summable_and_tsum_pi_prod_eq_pow (ι := ι) f hf
  rw [← h.2]
  exact h.1.sum_le_tsum S (fun a _ => Finset.prod_nonneg (fun i _ => h0 (a i)))

/-- A uniformly bounded finite budget automatically supplies
summability, directly from the pinned Mathlib. -/
theorem profile_summable_of_finite_budgets {I : Type*}
    (f : I → ℝ) (B : ℝ) (hf : ∀ i, 0 ≤ f i)
    (hB : ∀ S : Finset I, (∑ i ∈ S, f i) ≤ B) : Summable f :=
  summable_of_sum_le hf hB

#print axioms summable_and_tsum_pi_prod_eq_pow
#print axioms finite_profile_product_bound
#print axioms profile_summable_of_finite_budgets


/-- A common geometric majorant for the layers gives an explicit
bound on the total weight of every finite collection of profiles.
The infinite geometric series is taken directly from Mathlib. -/
theorem geometric_profile_budget {ι : Type} [Fintype ι]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (S : Finset (ι → ℕ)) :
    (∑ a ∈ S, ∏ i, q ^ a i) ≤ ((1-q)⁻¹) ^ Fintype.card ι := by
  have hq : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have h := finite_profile_product_bound (fun n : ℕ => q^n)
    (summable_geometric_of_abs_lt_one hq) (fun n => pow_nonneg hq0 n) S
  rwa [tsum_geometric_of_abs_lt_one hq] at h

/-- Taylor bounds reused from Eduardo Teixeira's
propcriticalHelpers.lean, using Mathlib's logarithm inequalities. -/
theorem profile_log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  constructor
  · refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
    have hx2 : 0 < x + 2 := by linarith
    rw [le_div_iff₀ hx2]
    nlinarith [mul_nonneg (sq_nonneg x) hx]
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
    linarith

#print axioms geometric_profile_budget
#print axioms profile_log_one_add_bounds

end PTGraphs

