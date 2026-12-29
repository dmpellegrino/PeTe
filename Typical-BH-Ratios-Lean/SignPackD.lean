import Full
namespace TypicalBH
open Real Filter Finset
private noncomputable def wSign {n : ℕ} (x y : Fin n → Bool) (b : Bool) : ℝ :=
  (1/2:ℝ)^(univ.filter (fun k => decide (x k = y k) = b)).card

private lemma wSignSum {n : ℕ} (y : Fin n → Bool) (b : Bool) :
    ∑ x : Fin n → Bool, wSign x y b = (3/2:ℝ)^n := by
  let f := fun i j => if decide (j = y i) = b then (1/2:ℝ) else 1
  have he (i : Fin n) : ∑ j : Bool, f i j = 3/2 := by
    unfold f
    rw [Fintype.sum_bool]
    cases y i <;> cases b <;> norm_num
  have h := Fintype.prod_sum (κ := fun _ : Fin n => Bool) f
  simp only [he, prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  apply sum_congr rfl
  intro x _
  unfold wSign f
  rw [← prod_filter, prod_const]

private lemma signStep {n k : ℕ} (z : Fin k → Fin n → Bool)
    (hk : (k:ℝ)*2*(3/2:ℝ)^n < 2^n * exp (-(n:ℝ)*log 2/4)) :
    ∃ x : Fin n → Bool, ∀ i b, n ≤ 4*(univ.filter (fun j => decide (x j = z i j) = b)).card := by
  let W := fun x => ∑ i, ∑ b, wSign x (z i) b
  have hsum : ∑ x, W x = (k:ℝ)*2*(3/2:ℝ)^n := by
    unfold W
    rw [sum_comm]
    simp_rw [Fintype.sum_bool, sum_add_distrib, wSignSum]
    simp
    ring
  obtain ⟨x,hx⟩ : ∃ x, W x < exp (-(n:ℝ)*log 2/4) := by
    by_contra! hb
    have h := (sum_le_sum (s := univ) fun x _ => hb x).trans_eq hsum
    simp at h
    rw [neg_mul] at hk
    exact hk.not_ge h
  refine ⟨x,?_⟩
  intro i b
  have hn (i : Fin k) (b : Bool) : 0 ≤ wSign x (z i) b := by unfold wSign; positivity
  have ht : wSign x (z i) b < exp (-(n:ℝ)*log 2/4) :=
    lt_of_le_of_lt ((single_le_sum (f := wSign x (z i)) (fun j _ => hn i j) (mem_univ b)).trans
      (single_le_sum (f := fun i => ∑ b, wSign x (z i) b)
        (fun j _ => sum_nonneg fun u _ => hn j u) (mem_univ i))) hx
  unfold wSign at ht
  rw [← log_lt_log_iff (by positivity) (exp_pos _), log_exp, log_pow, one_div, log_inv] at ht
  apply Nat.le_of_lt
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  apply lt_of_mul_lt_mul_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  linarith

theorem signPackD : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∃ z : Fin ⌈Real.exp (c*n)⌉₊ → Fin n → Bool, ∀ i j, i ≠ j → ∀ b : Bool,
      n ≤ 4*(Finset.univ.filter (fun k => decide (z i k = z j k) = b)).card := by
  let c := (3*log 2/4 - log (3/2))/2
  have hc : 0 < c := by
    have h := log_lt_log (by norm_num : (0:ℝ) < (3/2)^4)
      (by norm_num : (3/2:ℝ)^4 < 2^3)
    rw [log_pow, log_pow] at h
    push_cast at h
    unfold c; linarith
  refine ⟨c,hc,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (log 2 / c))] with n hn
  have hcn := (div_le_iff₀ hc).mp hn
  suffices ∀ k : ℕ, k ≤ ⌈exp (c*n)⌉₊ →
      ∃ z : Fin k → Fin n → Bool, ∀ i j, i ≠ j → ∀ b : Bool,
        n ≤ 4*(univ.filter (fun l => decide (z i l = z j l) = b)).card from this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨z,hz⟩ := ih (by omega)
    have hb : (k:ℝ)*2*(3/2:ℝ)^n < 2^n * exp (-(n:ℝ)*log 2/4) := by
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (Nat.lt_ceil.mp hk) (by norm_num : (0:ℝ)<2))
        (by positivity : 0 < (3/2:ℝ)^n)) ?_
      rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (exp_pos _).ne' (by norm_num), log_exp, log_pow,
        log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp]
      unfold c at *
      linarith
    obtain ⟨x,hx⟩ := signStep z hb
    refine ⟨Fin.cons x z, ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · rename_i j; intro _ b; simpa using hx j b
    · rename_i i; intro _ b; simpa [eq_comm] using hx i b
    · rename_i i j; intro h b; simpa using hz i j (fun h' => h (congrArg Fin.succ h')) b

#print axioms signPackD
end TypicalBH
