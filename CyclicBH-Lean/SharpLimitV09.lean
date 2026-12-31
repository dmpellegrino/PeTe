import SharpConstantV09

/-! Eventual admissibility of the balanced integer splitting and explicit
big-O scale from Lemma 4.7 and Section 5. -/
namespace CyclicBH
open Filter Topology

private theorem logpow_nat_div_zero (n : ℕ) :
    Tendsto (fun d : ℕ => (Real.log d)^n/(d:ℝ)) atTop (nhds 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using h

/-- The eligibility conditions on the rounded splitting are eventually true.
The extra inequality log d ≤ x allows the entire explicit remainder to be
bounded above by a constant times x log log d. -/
theorem balanced_split_eventually (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ d : ℕ in atTop,
      2 ≤ d ∧ 1 ≤ Real.log (Real.log d) ∧
      4 ≤ Real.sqrt (2*γ*d/Real.log d) ∧
      2*Real.sqrt (2*γ*d/Real.log d) ≤ (d:ℝ) ∧
      Real.log d ≤ Real.sqrt (2*γ*d/Real.log d) := by
  have hnat : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hloglog := Real.tendsto_log_atTop.comp hlog
  have hfirst := (logpow_nat_div_zero 1).eventually_le_const (show 0 < γ/8 by positivity)
  have hthird := (logpow_nat_div_zero 3).eventually_le_const (show 0 < 2*γ by positivity)
  filter_upwards [eventually_ge_atTop (2:ℕ), hloglog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop 1, hnat.eventually_ge_atTop (8*γ), hfirst, hthird]
    with d hd hdloglog hlogd hbig hsmall hcube
  change 1 ≤ Real.log (Real.log d) at hdloglog
  change 1 ≤ Real.log d at hlogd
  change 8*γ ≤ (d:ℝ) at hbig
  have hL : 0 < Real.log d := by linarith
  have hd0 : (0:ℝ) < d := by positivity
  have hsmall' := (div_le_iff₀ hd0).mp hsmall
  have hcube' := (div_le_iff₀ hd0).mp hcube
  refine ⟨hd,hdloglog,?_,?_,?_⟩
  · apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    apply (le_div_iff₀ hL).mpr
    simp only [pow_one] at hsmall'
    linarith
  · have hh : Real.sqrt (2*γ*d/Real.log d) ≤ (d:ℝ)/2 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      apply (div_le_iff₀ hL).mpr
      have hbd : 8*γ ≤ (d:ℝ)*Real.log d :=
        hbig.trans (le_mul_of_one_le_right hd0.le hlogd)
      nlinarith only [mul_le_mul_of_nonneg_right hbd hd0.le]
    linarith
  · apply (Real.le_sqrt hL.le (by positivity)).mpr
    apply (le_div_iff₀ hL).mpr
    nlinarith only [hcube']

/-- Conditional asymptotic conclusion in exactly the error scale of the
paper's Theorem A. A nonnegative constant K independent of d controls
the upper remainder. The unformalized sharp recurrence is input hrec. -/
theorem sharp_recurrence_eventual_bound (B : ℕ → ℝ) (γ C : ℝ)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hB : ∀ j, 0 < B j)
    (hcoarse : ∀ j : ℕ, 0 < j → Real.log (B j) ≤ C*j)
    (hrec : ∀ d m : ℕ, 2 ≤ m → 2*m ≤ d →
      B d ≤ B m * (((m:ℝ)+1)/(m-1))^(γ*((d:ℝ)-m)) *
        (Nat.choose (2*d) (2*m) : ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in atTop,
      B d ≤ Real.exp (2*Real.sqrt (2*γ)*Real.sqrt (d*Real.log d) +
        K*Real.sqrt (d/Real.log d)*Real.log (Real.log d)) := by
  let A := C + |Real.log (2*γ)| + 2*|Real.log 2| + 7
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨Real.sqrt (2*γ)*A, by positivity, ?_⟩
  filter_upwards [balanced_split_eventually γ hγ] with d hd
  rcases hd with ⟨hd, hll, hx, hxd, hLx⟩
  let x := Real.sqrt (2*γ*d/Real.log d)
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hA1 : C - Real.log (2*γ) + 2*Real.log 2 + 6 ≤ A - 1 := by
    dsimp [A]
    linarith only [neg_le_abs (Real.log (2*γ)), le_abs_self (Real.log 2)]
  have hAl : 0 ≤ A - 1 := by
    dsimp [A]
    linarith only [hC, abs_nonneg (Real.log (2*γ)), abs_nonneg (Real.log 2)]
  have hbase := sharp_recurrence_bound B γ C hγ hC hB hcoarse hrec d hd hx hxd
  dsimp only at hbase
  apply (Real.log_le_iff_le_exp (hB d)).mp
  refine hbase.trans ?_
  have hxEq : x = Real.sqrt (2*γ)*Real.sqrt (d/Real.log d) := by
    dsimp [x]
    rw [show 2*γ*(d:ℝ)/Real.log d = (2*γ)*(d/Real.log d) by ring, Real.sqrt_mul (by positivity)]
  have hErr : 4*Real.log d + x*(C+Real.log (Real.log d)-Real.log (2*γ)+2*Real.log 2+2) ≤
      x*A*Real.log (Real.log d) := by
    have H1 := mul_le_mul_of_nonneg_left hA1 hx0
    have H2 := mul_le_mul_of_nonneg_left hll hAl
    have H3 := mul_le_mul_of_nonneg_left H2 hx0
    linarith only [hLx,H1,H3]
  change _ ≤ _
  rw [show Real.sqrt (2*γ)*A*Real.sqrt (d/Real.log d)*Real.log (Real.log d) =
    x*A*Real.log (Real.log d) by rw [hxEq]; ring]
  change 2*Real.sqrt (2*γ)*Real.sqrt (d*Real.log d) + 4*Real.log d +
    x*(C + Real.log (Real.log d) - Real.log (2*γ) + 2*Real.log 2 + 2) ≤ _
  linarith only [hErr]

/-- The coarse exponential estimate required by the final numerical step
is already a theorem for the actual optimal uniform BH constants. -/
theorem optimalUniformBH_coarse_log (q : ℕ) [NeZero q] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 0 < d →
      Real.log (optimalUniformBH q d) ≤ C*d := by
  let Q := Real.log ((q:ℝ)+2)
  let A := 1+4*(q:ℝ)*q
  let C := 2*Q+7+Real.log A
  have hQ : 0 ≤ Q := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg (q:ℝ)]
  have hAl : 0 ≤ Real.log A := Real.log_nonneg hA
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro d hd
  have hpos : 0 < loss q d 1 := loss_pos q d 1 (by decide) hd
  have hmem : loss q d 1 * A ∈ admissibleUniformBH q d := by
    refine ⟨mul_nonneg hpos.le (by linarith), fun n => ?_⟩
    simpa only [ZMod.card] using coarse (cyc q) (cyc_inj q) (cyc_zero q)
      (cyc_add q) (cyc_norm q) n d hd
  have hle : optimalUniformBH q d ≤ loss q d 1 * A :=
    csInf_le ⟨1, fun _ hz => admissibleUniformBH_ge_one q hd hz⟩ hmem
  have hopt : 0 < optimalUniformBH q d :=
    zero_lt_one.trans_le (optimalUniformBH_bounds q hd).1
  have hlog := Real.log_le_log hopt hle
  rw [Real.log_mul hpos.ne' (by linarith)] at hlog
  have h1 := log_loss_one q d hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  dsimp [C]
  linarith only [hlog,h1,mul_le_mul_of_nonneg_right hd1 hAl]

/-- With only the precise recurrence of Proposition 4.3 as a hypothesis,
the actual optimal uniform BH constants satisfy the published leading
constant and remainder. -/
theorem optimalUniformBH_sharp_from_recurrence (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hrec : ∀ d m : ℕ, 2 ≤ m → 2*m ≤ d →
      optimalUniformBH q d ≤ optimalUniformBH q m *
        (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d:ℝ)-m)) *
        (Nat.choose (2*d) (2*m) : ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in atTop,
      optimalUniformBH q d ≤ Real.exp
       (2*Real.sqrt (2*gammaPotts q)*Real.sqrt (d*Real.log d) +
        K*Real.sqrt (d/Real.log d)*Real.log (Real.log d)) := by
  obtain ⟨C,hC,hco⟩ := optimalUniformBH_coarse_log q
  let B := fun d : ℕ => if d = 0 then 1 else optimalUniformBH q d
  have hB : ∀ d, 0 < B d := by
    intro d
    by_cases hd : d = 0
    · simp [B,hd]
    · simp only [B,if_neg hd]
      exact zero_lt_one.trans_le (optimalUniformBH_bounds q (Nat.pos_of_ne_zero hd)).1
  have hco' : ∀ d : ℕ, 0 < d → Real.log (B d) ≤ C*d := by
    intro d hd
    simpa only [B,if_neg hd.ne'] using hco d hd
  have hrec' : ∀ d m : ℕ, 2 ≤ m → 2*m ≤ d →
      B d ≤ B m * (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d:ℝ)-m)) *
        (Nat.choose (2*d) (2*m) : ℝ) := by
    intro d m hm hd
    have hmd : m ≠ 0 := by omega
    have hdd : d ≠ 0 := by omega
    simpa only [B,if_neg hdd,if_neg hmd] using hrec d m hm hd
  obtain ⟨K,hK,h⟩ := sharp_recurrence_eventual_bound B (gammaPotts q) C
    (gammaPotts_pos q hq) hC hB hco' hrec'
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with d hd hdp
  simpa only [B,if_neg hdp.ne'] using hd

end CyclicBH

#print axioms CyclicBH.balanced_split_eventually
#print axioms CyclicBH.sharp_recurrence_eventual_bound
#print axioms CyclicBH.optimalUniformBH_coarse_log
#print axioms CyclicBH.optimalUniformBH_sharp_from_recurrence
