import CyclicBH_V09

namespace CyclicBH
open Finset

/-- Abstract row interpolation for an overlapping uniform cover. The sole
additional input is the hypergraph product/marginal inequality for the rows.
No disjointness of projections is required. -/
theorem bleiOverlap_of_fiberProduct
    {I Y : Type} {X : I → Type} [Fintype I] [Nonempty I] [Fintype Y]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (m d : ℝ) (hm : 0 < m) (hd : 0 < d)
    (p : (i : I) → Y → X i) (b : Y → ℝ) (hb : ∀ y, 0 ≤ b y)
    (B : I → ℝ) (hB : ∀ i, 0 < B i)
    (hrow : ∀ i, ∑ x, row (p i) b x ^ (m/(m+1)) ≤ B i)
    (hprod : (∑ y, ∏ i, (row (p i) b (p i y) ^ (m/(m+1))) ^
      (d/(m * Fintype.card I))) ≤ ∏ i, B i ^ (d/(m * Fintype.card I))) :
    (∑ y, b y ^ (2*d/(d+1))) ≤
      ∏ i, B i ^ ((d*(m+1))/(m * Fintype.card I * (d+1))) := by
  classical
  let k : ℝ := Fintype.card I
  let D : ℝ := d+1
  let α : ℝ := d/(k*D)
  let lambda : ℝ := d/(m*k)
  have hk : 0 < k := by unfold k; exact_mod_cast Fintype.card_pos (α := I)
  have hD : 0 < D := by unfold D; positivity
  have ha : 0 < α := by unfold α; positivity
  have hlambda : 0 < lambda := by unfold lambda; positivity
  let A (i : I) (y : Y) : ℝ := row (p i) b (p i y) ^ (m/(m+1))
  let C (i : I) (y : Y) : ℝ := b y ^ 2 / row (p i) b (p i y) ^ (1/(m+1))
  have hA (i y) : 0 ≤ A i y := Real.rpow_nonneg (row_nonneg _ _ _) _
  have hC (i y) : 0 ≤ C i y := div_nonneg (sq_nonneg _) (Real.rpow_nonneg (row_nonneg _ _ _) _)
  let w : Option I → ℝ := fun i => i.elim (1/D) (fun _ => α)
  let L : Option I → ℝ := fun i => i.elim (∏ i, B i ^ lambda) B
  let G : Option I → Y → ℝ := fun i => i.elim (fun y => ∏ j, A j y ^ lambda) C
  have hw (i : Option I) : 0 ≤ w i := by cases i <;> simp [w, ha.le, hD.le]
  have hsumw : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    simp only [w, Option.elim, sum_const, card_univ, nsmul_eq_mul]
    change 1/D + k*α = 1
    unfold α D
    field_simp
    ring
  have hl (i : Option I) : 0 < L i := by
    cases i with
    | none => exact prod_pos fun j _ => Real.rpow_pos_of_pos (hB j) _
    | some i => exact hB i
  have hg (i y) : 0 ≤ G i y := by
    cases i with
    | none => exact prod_nonneg fun j _ => Real.rpow_nonneg (hA j y) _
    | some i => exact hC i y
  have hgSum (i : Option I) : ∑ y, G i y ≤ L i := by
    cases i with
    | none => exact hprod
    | some i => exact (row_sum (p i) b m hm).trans_le (hrow i)
  have h := wHolder w L G hw hsumw hl hg hgSum
  simp only [Fintype.prod_option, L, G, w, Option.elim] at h
  have hpoint (y : Y) :
      b y ^ (2*d/(d+1)) ≤ (∏ i, A i y ^ lambda) ^ (1/D) * ∏ i, C i y ^ α := by
    by_cases hz : b y = 0
    · rw [hz, Real.zero_rpow (by positivity)]
      exact mul_nonneg (Real.rpow_nonneg (prod_nonneg fun i _ => Real.rpow_nonneg (hA i y) _) _)
        (prod_nonneg fun i _ => Real.rpow_nonneg (hC i y) _)
    have hr (i : I) : 0 < row (p i) b (p i y) := row_pos _ _ _ hz
    have key (i : I) : (A i y ^ lambda) ^ (1/D) * C i y ^ α = (b y ^ 2) ^ α := by
      unfold A C
      rw [Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg (hr i).le _),
        ← Real.rpow_mul (Real.rpow_nonneg (hr i).le _), ← Real.rpow_mul (hr i).le,
        ← Real.rpow_mul (hr i).le]
      have he : m/(m+1)*(lambda*(1/D)) = 1/(m+1)*α := by
        unfold lambda α D
        field_simp
      rw [he]
      exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hr i) _).ne'
    rw [← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (hA i y) _),
      ← prod_mul_distrib]
    simp_rw [key]
    rw [← Real.rpow_sum_of_pos (sq_pos_of_ne_zero hz), sum_const, card_univ, nsmul_eq_mul]
    change _ ≤ (b y ^ 2) ^ (k*α)
    rw [← Real.rpow_natCast_mul (hb y)]
    apply le_of_eq
    congr 1
    unfold α D
    push_cast
    field_simp
  refine (sum_le_sum (fun y _ => hpoint y)).trans (h.trans_eq ?_)
  rw [← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (hB i).le _),
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← Real.rpow_mul (hB i).le, ← Real.rpow_add (hB i)]
  congr 1
  unfold lambda α D k
  field_simp
  ring

/-- Weighted Hölder with genuine, possibly vanishing, marginal sums.
Zero-weight factors cause no problem because Lean uses x^0=1. -/
theorem weightedHolder_nonnegative {I Y : Type} [Fintype I] [Fintype Y]
    (w : I → ℝ) (f : I → Y → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hf : ∀ i y, 0 ≤ f i y) :
    ∑ y, ∏ i, (f i y) ^ w i ≤ ∏ i, (∑ y, f i y) ^ w i := by
  classical
  by_cases hL : ∀ i, w i ≠ 0 → 0 < ∑ y, f i y
  · let g (i : I) (y : Y) := if w i = 0 then 0 else f i y
    let L (i : I) := if w i = 0 then 1 else ∑ y, f i y
    have hl (i) : 0 < L i := by
      unfold L
      split_ifs with hi
      · exact zero_lt_one
      · exact hL i hi
    have hg (i y) : 0 ≤ g i y := by unfold g; split_ifs; exact le_rfl; exact hf i y
    have hb (i) : ∑ y, g i y ≤ L i := by
      by_cases hi : w i = 0
      · simp [g, L, hi]
      · simp [g, L, hi]
    have h := wHolder w L g hw hs hl hg hb
    have he (i y) : (g i y) ^ w i = (f i y) ^ w i := by
      by_cases hi : w i=0 <;> simp [g, hi]
    have hE (i) : L i ^ w i = (∑ y, f i y) ^ w i := by
      by_cases hi : w i=0 <;> simp [L, hi]
    simp only [he, hE] at h
    exact h
  · push Not at hL
    obtain ⟨i,hi,hLi⟩ := hL
    have hsum0 : (∑ y, f i y) = 0 := le_antisymm hLi (sum_nonneg fun y _ => hf i y)
    have hzero (y : Y) : f i y = 0 := by
      have h := single_le_sum (f := f i) (fun z _ => hf i z) (mem_univ y)
      rw [hsum0] at h
      exact le_antisymm h (hf i y)
    have hprod0 (y : Y) : (∏ j, (f j y)^w j) = 0 :=
      prod_eq_zero (mem_univ i) (by rw [hzero, Real.zero_rpow hi])
    simp_rw [hprod0, sum_const_zero]
    exact prod_nonneg fun j _ => Real.rpow_nonneg (sum_nonneg fun y _ => hf j y) _


#print axioms CyclicBH.bleiOverlap_of_fiberProduct
#print axioms CyclicBH.weightedHolder_nonnegative
end CyclicBH
