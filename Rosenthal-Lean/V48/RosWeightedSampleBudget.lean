import RosWeightedRepeat
open Finset
namespace RosWeighted
noncomputable section

/-- Every real threshold at least one has a dyadic integer above it and
no greater than twice the threshold. -/
theorem dyadic_ceiling {T : ℝ} (hT : 1 ≤ T) :
    ∃ e : ℕ, T ≤ (2:ℝ)^e ∧ (2:ℝ)^e ≤ 2*T := by
  have he : ∃ e : ℕ, T ≤ (2:ℝ)^e := by
    obtain ⟨e,he⟩ := pow_unbounded_of_one_lt T (by norm_num : (1:ℝ)<2)
    exact ⟨e,he.le⟩
  let e := Nat.find he
  have hle : T ≤ (2:ℝ)^e := Nat.find_spec he
  refine ⟨e,hle,?_⟩
  by_cases h0 : e = 0
  · rw [h0,pow_zero]
    linarith
  have hp : e-1 < Nat.find he := by change e-1 < e; omega
  have hh : ¬ T ≤ (2:ℝ)^(e-1) := Nat.find_min he hp
  have hlt : (2:ℝ)^(e-1) < T := lt_of_not_ge hh
  have hp2 : (2:ℝ)^e = (2:ℝ)^(e-1)*2 := by
    conv => lhs; rw [show e = (e-1)+1 by omega, pow_succ]
  rw [hp2]
  linarith

/-- A common dyadic sample size with a prescribed budget, given a bound
on the unnormalized sum of list costs. -/
theorem choose_sample_size {p B c : ℝ} (hp : 2 < p) (hB : 1 ≤ B)
    (hc : 0 < c) (hc1 : c ≤ 1) {J : ℕ} (l : Fin J → ℕ)
    (hl : ∀ j, ∃ e : ℕ, l j = 2^e)
    (hcost : ∑ j, (l j:ℝ)^(1/(p-1)) ≤ B) :
    ∃ M : ℕ, 0 < M ∧ (∀ j, l j ∣ M) ∧
      ∑ j, ((l j:ℝ)/M)^(1/(p-1)) ≤ c ∧
      (M:ℝ) ≤ 2*(B/c)^(p-1) := by
  have hr : 0 < p-1 := by linarith
  let T := (B/c)^(p-1)
  have hBdiv : 1 ≤ B/c := (le_div_iff₀ hc).2 (by linarith)
  have hT : 1 ≤ T := Real.one_le_rpow hBdiv hr.le
  obtain ⟨e,he,he2⟩ := dyadic_ceiling hT
  let M : ℕ := 2^e
  have hM : 0 < M := by unfold M; positivity
  have hMR : (M:ℝ)=(2:ℝ)^e := by simp [M]
  have hMT : T ≤ (M:ℝ) := by rwa [hMR]
  have hroot : B/c ≤ (M:ℝ)^(1/(p-1)) := by
    have h := Real.rpow_le_rpow (show 0 ≤ T by linarith) hMT (by positivity : 0 ≤ 1/(p-1))
    unfold T at h
    rw [← Real.rpow_mul (by linarith : 0 ≤ B/c), show (p-1)*(1/(p-1))=1 by field_simp [hr.ne'], Real.rpow_one] at h
    exact h
  have hMroot : 0 < (M:ℝ)^(1/(p-1)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _
  refine ⟨M,hM,?_,?_,?_⟩
  · intro j
    obtain ⟨f,hf⟩ := hl j
    have hsingle : (l j:ℝ)^(1/(p-1)) ≤ B := (single_le_sum
      (f := fun j => (l j:ℝ)^(1/(p-1))) (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (mem_univ j)).trans hcost
    have hBc : B ≤ B/c := (le_div_iff₀ hc).2 (by nlinarith)
    have hle := hsingle.trans (hBc.trans hroot)
    have hle' := (Real.rpow_le_rpow_iff (Nat.cast_nonneg (l j)) (Nat.cast_nonneg M) (by positivity : 0 < 1/(p-1))).mp hle
    have hnat : l j ≤ M := by exact_mod_cast hle'
    rw [hf]
    have hfe : f ≤ e := by
      by_contra! hh
      have hlt : (2:ℕ)^e < 2^f := pow_lt_pow_right₀ (by norm_num) hh
      rw [hf] at hnat
      exact (not_lt_of_ge hnat) hlt
    exact pow_dvd_pow 2 hfe
  · simp_rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg M), div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hMroot).2
    have h := (div_le_iff₀ hc).mp hroot
    exact hcost.trans (by linarith)
  · rw [hMR]
    exact he2

#print axioms dyadic_ceiling
#print axioms choose_sample_size
end
end RosWeighted
