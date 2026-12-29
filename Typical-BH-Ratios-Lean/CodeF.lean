import SignPackD
namespace TypicalBH
open Real Finset

theorem codeF {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] {m M : ℕ} {L : ℝ}
    (h : (M:ℝ)*2^m < (Fintype.card A:ℝ)^m * exp (-L*log (Fintype.card A))) :
    ∃ z : Fin M → Fin m → A, ∀ i j, i ≠ j →
      L ≤ ((univ.filter (fun k => z i k ≠ z j k)).card:ℝ) := by
  let N : ℝ := Fintype.card A
  have hn : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos (α := A)
  have hp : 0 < N := by linarith
  let w := fun x y : Fin m → A => N⁻¹ ^ (univ.filter (fun k => x k ≠ y k)).card
  have hs (y : Fin m → A) : ∑ x, w x y ≤ 2^m := by
    let f := fun i j => if j ≠ y i then N⁻¹ else 1
    have hf (i : Fin m) : ∑ j, f i j ≤ 2 := by
      calc
        _ ≤ ∑ j : A, (N⁻¹ + if j = y i then 1 else 0) := by
          apply sum_le_sum
          intro j _
          by_cases hji : j = y i
          · simp [f, hji, inv_nonneg.mpr hp.le]
          · simp [f,hji]
        _ = 2 := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
          change N * N⁻¹ + _ = _
          rw [mul_inv_cancel₀ hp.ne']
          simp
          norm_num
    have he : ∑ x, w x y = ∏ i, ∑ j, f i j := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro x _
      unfold w f
      rw [← prod_filter, prod_const]
    rw [he]
    simpa using prod_le_prod (s := univ) (f := fun i => ∑ j, f i j)
      (g := fun _ => (2:ℝ)) (fun i _ => sum_nonneg fun j _ => by
        unfold f; split <;> positivity) (fun i _ => hf i)
  induction M with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ M ih =>
    have hM : (M:ℝ)*2^m < N^m * exp (-L * log N) :=
      lt_trans (mul_lt_mul_of_pos_right (by simp : (M:ℝ) < ↑(M+1 : ℕ)) (by positivity)) h
    obtain ⟨z,hz⟩ := ih hM
    obtain ⟨x,hx⟩ : ∃ x, (∑ i, w x (z i)) < exp (-L * log N) := by
      by_contra! hb
      have hh := sum_le_sum (s := univ) fun x _ => hb x
      rw [sum_comm (f := fun x i => w x (z i))] at hh
      have hu := hh.trans (sum_le_sum (s := univ) fun i _ => hs (z i))
      apply hM.not_ge
      simpa [N] using hu
    have hd (i : Fin M) : L ≤ ((univ.filter (fun k => x k ≠ z i k)).card:ℝ) := by
      have hh : w x (z i) < exp (-L * log N) :=
        lt_of_le_of_lt (single_le_sum (f := fun j => w x (z j))
          (fun j _ => by unfold w; positivity) (mem_univ i)) hx
      unfold w at hh
      rw [← log_lt_log_iff (by positivity) (exp_pos _), log_exp, log_pow, log_inv] at hh
      by_contra! hlt
      linarith [mul_le_mul_of_nonneg_right hlt.le (log_nonneg hn)]
    refine ⟨Fin.cons x z, ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · rename_i j; intro _; simpa using hd j
    · rename_i i; intro _; simpa [ne_comm] using hd i
    · rename_i i j; intro hij; simpa using hz i j (fun h' => hij (congrArg Fin.succ h'))

#print axioms codeF
end TypicalBH
