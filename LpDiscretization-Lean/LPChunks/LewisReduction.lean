import Mathlib

open scoped BigOperators

namespace PTLewis

/-- Replacing a scalar evaluation by k equal copies, with each row
scaled by k^(-1/p), preserves the pth moment exactly. -/
theorem split_evaluation_power (p x : ℝ) (k : ℕ)
    (hp : 0 < p) (hk : 0 < k) :
    (k : ℝ)*|( (k : ℝ)^(-1/p)) * x|^p = |x|^p := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs : 0 ≤ (k : ℝ)^(-1/p) := Real.rpow_nonneg hk'.le _
  rw [abs_mul, abs_of_nonneg hs, Real.mul_rpow hs (abs_nonneg x),
    ← Real.rpow_mul hk'.le]
  have he : (-1/p)*p = -1 := by field_simp [ne_of_gt hp]
  rw [he, Real.rpow_neg_one]
  calc
    _ = ((k : ℝ)*(k : ℝ)⁻¹)*|x|^p := by ring
    _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt hk'), one_mul]

/-- The actual sum over k copies, not merely a weighted identity. -/
theorem split_evaluation_sum (p x : ℝ) (k : ℕ)
    (hp : 0 < p) (hk : 0 < k) :
    (∑ _i : Fin k, |((k : ℝ)^(-1/p))*x|^p) = |x|^p := by
  calc
    _ = (k : ℝ)*|((k : ℝ)^(-1/p))*x|^p := by simp
    _ = _ := split_evaluation_power p x k hp hk

/-- Summing over labels preserves the original pth moment. -/
theorem split_family_moment {I : Type*} [Fintype I]
    (p : ℝ) (x : I → ℝ) (k : I → ℕ)
    (hp : 0 < p) (hk : ∀ i, 0 < k i) :
    (∑ i, ∑ _j : Fin (k i), |((k i : ℝ)^(-1/p))*x i|^p) =
      ∑ i, |x i|^p := by
  apply Finset.sum_congr rfl
  intro i _
  exact split_evaluation_sum p (x i) (k i) hp (hk i)

/-- Each individual linear cost is preserved by division among copies. -/
theorem split_cost_sum (c : ℝ) (k : ℕ) (hk : 0 < k) :
    (∑ _i : Fin k, c/(k : ℝ)) = c := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    _ = (k : ℝ)*(c/(k : ℝ)) := by simp
    _ = c := by field_simp [ne_of_gt hk']

/-- Summing the pointwise copy bounds gives the precise total-size
estimate before substituting the manuscript's b0 = 8B/N. -/
theorem split_cardinality_bound {I : Type*} [Fintype I]
    (k : I → ℕ) (w : I → ℝ) (b : ℝ)
    (_hb : 0 < b) (hk : ∀ i, 1 ≤ k i)
    (hupper : ∀ i, (k i : ℝ) ≤ 1+w i/b) :
    (Fintype.card I : ℝ) ≤ ∑ i, (k i : ℝ) ∧
      (∑ i, (k i : ℝ)) ≤ (Fintype.card I : ℝ)+(∑ i, w i)/b := by
  constructor
  · calc
      _ = ∑ _i : I, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by exact_mod_cast hk i)
  · calc
      _ ≤ ∑ i, (1+w i/b) := Finset.sum_le_sum (fun i _ => hupper i)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_div]; simp

/-- Inserting the chosen normalization yields M ≤ 9N/8. -/
theorem split_nine_eighths (N M B : ℝ) (_hN : 0 < N) (hB : 0 < B)
    (hM : M ≤ N+B/(8*B/N)) :
    M ≤ 9*N/8 := by
  have hq : B/(8*B/N) = N/8 := by
    field_simp [ne_of_gt _hN, ne_of_gt hB]; ring
  rw [hq] at hM
  linarith only [hM]

#print axioms split_evaluation_power
#print axioms split_evaluation_sum
#print axioms split_family_moment
#print axioms split_cost_sum
#print axioms split_cardinality_bound
#print axioms split_nine_eighths


/-- The manuscript's copy count is an actual natural number, including
the zero-row case. -/
theorem split_choose_copies (a : ℝ) (ha : 0 ≤ a) :
    ∃ k : ℕ, 1 ≤ k ∧ a ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1+a := by
  let k := max 1 ⌈a⌉₊
  have hceil : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hupper : (⌈a⌉₊ : ℝ) < a+1 := Nat.ceil_lt_add_one ha
  refine ⟨k, le_max_left _ _, ?_, ?_⟩
  · exact hceil.trans (Nat.cast_le.mpr (le_max_right _ _))
  · dsimp [k]
    rw [Nat.cast_max]
    exact max_le (by push_cast; linarith only [ha]) (by linarith only [hupper])

/-- Choose all copy counts and bound their total before normalizing. -/
theorem split_choose_family {I : Type*} [Fintype I]
    (a : I → ℝ) (b : ℝ) (ha : ∀ i, 0 ≤ a i) (hb : 0 < b) :
    ∃ k : I → ℕ, (∀ i, 1 ≤ k i) ∧
      (∀ i, a i ≤ (k i : ℝ)*b) ∧
      (Fintype.card I : ℝ) ≤ (∑ i, (k i : ℝ)) ∧
      (∑ i, (k i : ℝ)) ≤ (Fintype.card I : ℝ)+(∑ i, a i)/b := by
  classical
  have h i := split_choose_copies (a i/b) (div_nonneg (ha i) hb.le)
  choose k hk hl hu using h
  refine ⟨k,hk,fun i => (div_le_iff₀ hb).mp (hl i), ?_⟩
  exact split_cardinality_bound k a b hb hk hu

/-- A weight on the split rows can be collapsed by taking the
arithmetic mean of the weights over the copies of each original row. -/
theorem split_weighted_evaluation (p x : ℝ) (k : ℕ) (w : Fin k → ℝ)
    (hp : 0 < p) (hk : 0 < k) :
    (∑ j, w j*|((k : ℝ)^(-1/p))*x|^p) =
      ((∑ j, w j)/(k : ℝ))*|x|^p := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := split_evaluation_power p x k hp hk
  have he : |((k : ℝ)^(-1/p))*x|^p = |x|^p/(k : ℝ) := by
    apply (eq_div_iff (ne_of_gt hk')).2
    simpa only [mul_comm] using h
  rw [he, ← Finset.sum_mul]
  ring

/-- The same collapsed weight preserves each cost coordinate. -/
theorem split_weighted_cost (c : ℝ) (k : ℕ) (w : Fin k → ℝ) :
    (∑ j, w j*(c/(k : ℝ))) = ((∑ j, w j)/(k : ℝ))*c := by
  rw [← Finset.sum_mul]
  ring

/-- Collapsing nonnegative weights gives nonnegative original weights. -/
theorem split_weighted_nonneg (k : ℕ) (w : Fin k → ℝ)
    (hw : ∀ j, 0 ≤ w j) :
    0 ≤ (∑ j, w j)/(k : ℝ) :=
  div_nonneg (Finset.sum_nonneg (fun j _ => hw j)) (Nat.cast_nonneg k)

/-- The family of split evaluations collapses exactly, with no
additional relative approximation error. -/
theorem split_weighted_family {I : Type*} [Fintype I]
    (p : ℝ) (x : I → ℝ) (k : I → ℕ) (w : (i : I) → Fin (k i) → ℝ)
    (hp : 0 < p) (hk : ∀ i, 0 < k i) :
    (∑ i, ∑ j, w i j*|((k i : ℝ)^(-1/p))*x i|^p) =
      ∑ i, ((∑ j, w i j)/(k i : ℝ))*|x i|^p := by
  apply Finset.sum_congr rfl
  intro i _
  exact split_weighted_evaluation p (x i) (k i) (w i) hp (hk i)

#print axioms split_choose_copies
#print axioms split_choose_family
#print axioms split_weighted_evaluation
#print axioms split_weighted_cost
#print axioms split_weighted_nonneg
#print axioms split_weighted_family

noncomputable section

open Classical

local instance (priority := low) (P : Prop) : Decidable P := Classical.propDecidable P


/-- Collapsing copies never increases support: every nonzero
collapsed coordinate has a nonzero copy above it. -/
theorem split_collapsed_support {I : Type*} [Fintype I]
    (k : I → ℕ) (w : (i : I) → Fin (k i) → ℝ) :
    (Finset.univ.filter (fun i : I => (∑ j, w i j)/(k i : ℝ) ≠ 0)).card ≤
      (Finset.univ.filter (fun a : Σ i : I, Fin (k i) => w a.1 a.2 ≠ 0)).card := by
  classical
  let S : Finset (Σ i : I, Fin (k i)) :=
    Finset.univ.filter (fun a => w a.1 a.2 ≠ 0)
  have hsub : Finset.univ.filter (fun i : I =>
      (∑ j, w i j)/(k i : ℝ) ≠ 0) ⊆ S.image Sigma.fst := by
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    have hex : ∃ j : Fin (k i), w i j ≠ 0 := by
      by_cases hex : ∃ j : Fin (k i), w i j ≠ 0
      · exact hex
      · have hz (j : Fin (k i)) : w i j = 0 := by
          by_contra hj
          exact hex ⟨j, hj⟩
        exfalso
        exact hne (by simp [hz])
    obtain ⟨j, hj⟩ := hex
    exact Finset.mem_image.mpr ⟨⟨i,j⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hj⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- All prescribed cost coordinates collapse with the same weights. -/
theorem split_weighted_cost_family {I J : Type*} [Fintype I]
    (k : I → ℕ) (w : (i : I) → Fin (k i) → ℝ) (c : I → J → ℝ) :
    ∀ t, (∑ i, ∑ j, w i j*(c i t/(k i : ℝ))) =
      ∑ i, ((∑ j, w i j)/(k i : ℝ))*c i t := by
  intro t
  apply Finset.sum_congr rfl
  intro i _
  exact split_weighted_cost (c i t) (k i) (w i)

/-- Recomposition simultaneously transfers relative moments, exact
costs, and the support bound; it adds no approximation loss. -/
theorem split_collapse_transfer {I Y J : Type*} [Fintype I]
    (p eps : ℝ) (k : I → ℕ) (w : (i : I) → Fin (k i) → ℝ)
    (x : I → Y → ℝ) (c : I → J → ℝ) (K : ℕ)
    (hp : 0 < p) (hk : ∀ i, 0 < k i)
    (hw : ∀ i j, 0 ≤ w i j)
    (hs : (Finset.univ.filter (fun a : Σ i : I, Fin (k i) =>
      w a.1 a.2 ≠ 0)).card ≤ K)
    (hm : ∀ y, (1-eps)*(∑ i, |x i y|^p) ≤
      (∑ i, ∑ j, w i j*|((k i : ℝ)^(-1/p))*x i y|^p) ∧
      (∑ i, ∑ j, w i j*|((k i : ℝ)^(-1/p))*x i y|^p) ≤
        (1+eps)*(∑ i, |x i y|^p))
    (hc : ∀ t, (∑ i, ∑ j, w i j*(c i t/(k i : ℝ))) = ∑ i, c i t) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧
      (Finset.univ.filter (fun i => u i ≠ 0)).card ≤ K ∧
      (∀ y, (1-eps)*(∑ i, |x i y|^p) ≤ ∑ i, u i*|x i y|^p ∧
        (∑ i, u i*|x i y|^p) ≤ (1+eps)*(∑ i, |x i y|^p)) ∧
      (∀ t, (∑ i, u i*c i t) = ∑ i, c i t) := by
  classical
  let u : I → ℝ := fun i => (∑ j, w i j)/(k i : ℝ)
  refine ⟨u, fun i => split_weighted_nonneg (k i) (w i) (hw i),
    (split_collapsed_support k w).trans hs, ?_, ?_⟩
  · intro y
    have hy := hm y
    rw [split_weighted_family p (fun i => x i y) k w hp hk] at hy
    exact hy
  · intro t
    exact (split_weighted_cost_family k w c t).symm.trans (hc t)

#print axioms split_collapsed_support
#print axioms split_weighted_cost_family
#print axioms split_collapse_transfer

end


/-- Stationarity in every admissible two-sided direction.
The calculus step is Mathlib's Fermat theorem; constructing the
actual Lewis objective and its directional derivatives remains separate. -/
theorem lewis_stationary_direction {D : Type*}
    (F : D → ℝ → ℝ) (A B : D → ℝ)
    (hmin : ∀ d, IsLocalMin (F d) 0)
    (hderiv : ∀ d, HasDerivAt (F d) (A d-B d) 0) :
    ∀ d, A d = B d := by
  intro d
  exact sub_eq_zero.mp ((hmin d).hasDerivAt_eq_zero (hderiv d))

#print axioms lewis_stationary_direction

end PTLewis

