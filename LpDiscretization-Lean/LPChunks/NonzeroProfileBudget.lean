import LPChunks.GraphEntropy

open scoped BigOperators

namespace PTGraphs

/-- Remove the zero profile from the geometric product estimate.
This is the subtraction needed for the small Lovett--Meka budget. -/
theorem nonzero_geometric_profile_budget {J : Type} [Fintype J]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (S : Finset (J → ℕ)) (hS : (0 : J → ℕ) ∉ S) :
    (∑ a ∈ S, ∏ j, q ^ a j) ≤
      ((1-q)⁻¹) ^ Fintype.card J - 1 := by
  classical
  have h := geometric_profile_budget q hq0 hq1 (insert (0 : J → ℕ) S)
  rw [Finset.sum_insert hS] at h
  have hz : (∏ j : J, q ^ ((0 : J → ℕ) j)) = 1 := by simp
  rw [hz] at h
  linarith only [h]

/-- Bernoulli's inequality in the direction needed to bound the
inverse geometric product, with an explicit finite-dimensional loss. -/
theorem profile_bernoulli (q : ℝ) (hq1 : q ≤ 1)
    (m : ℕ) : 1-(m : ℝ)*q ≤ (1-q)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq1)
    have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg q)
    nlinarith only [h, hnn]

/-- For m q at most one half, the excess over the zero profile
is bounded by 2 m q. No asymptotic estimate is used. -/
theorem nonzero_profile_explicit {J : Type} [Fintype J]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmq : (Fintype.card J : ℝ)*q ≤ 1/2)
    (S : Finset (J → ℕ)) (hS : (0 : J → ℕ) ∉ S) :
    (∑ a ∈ S, ∏ j, q ^ a j) ≤ 2*(Fintype.card J : ℝ)*q := by
  let x : ℝ := (Fintype.card J : ℝ)*q
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hq0
  have hx1 : x ≤ 1/2 := hmq
  have hpos : 0 < (1-q)^Fintype.card J :=
    pow_pos (sub_pos.mpr hq1) _
  have hb : 1-x ≤ (1-q)^Fintype.card J :=
    profile_bernoulli q hq1.le _
  have hprod : 1 ≤ (1+2*x)*(1-q)^Fintype.card J := by
    have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+2*x by linarith)
    have hnn := mul_nonneg hx (show 0 ≤ 1-2*x by linarith)
    nlinarith only [h, hnn]
  have hi : ((1-q)⁻¹)^Fintype.card J ≤ 1+2*x := by
    rw [inv_pow, ← one_div]
    exact (div_le_iff₀ hpos).2 hprod
  have hs := nonzero_geometric_profile_budget q hq0 hq1 S hS
  rw [mul_assoc]
  change _ ≤ 2*x
  linarith only [hs, hi]

#print axioms nonzero_geometric_profile_budget
#print axioms profile_bernoulli
#print axioms nonzero_profile_explicit

/-- The actual finite family is partitioned into fibers of its
profile. A count and a threshold bound on each fiber imply the
geometric product estimate for the total exponential mass. The
counting inequality itself is an explicit hypothesis. -/
theorem finite_record_profile_mass {H : Type*} {J : Type} [Fintype J] [DecidableEq J]
    (S : Finset H) (nu : H → J → ℕ) (lam : H → ℝ)
    (cost : (J → ℕ) → ℝ) (M q : ℝ)
    (_hM : 0 ≤ M) (hq : 0 ≤ q)
    (hcount : ∀ a : J → ℕ,
      ((S.filter (fun r => nu r = a)).card : ℝ) ≤ M*Real.exp (cost a))
    (hthreshold : ∀ r ∈ S,
      Real.exp (-(lam r)^2/16) ≤
        Real.exp (-cost (nu r)) * ∏ j, q^(nu r j)) :
    (∑ r ∈ S, Real.exp (-(lam r)^2/16)) ≤
      M * ∑ a ∈ S.image nu, ∏ j, q^a j := by
  classical
  let A := S.image nu
  let F : (J → ℕ) → Finset H := fun a => S.filter (fun r => nu r = a)
  have hcover : A.biUnion F = S := by
    ext r
    constructor
    · intro hr
      obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hr
      exact (Finset.mem_filter.mp ha).1
    · intro hr
      exact Finset.mem_biUnion.mpr
        ⟨nu r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,
          Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  have hd : Set.PairwiseDisjoint (↑A : Set (J → ℕ)) F := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro r ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans
      (Finset.mem_filter.mp hb).2)
  have hfiber (a : J → ℕ) :
      (∑ r ∈ F a, Real.exp (-(lam r)^2/16)) ≤
        M*(∏ j, q^a j) := by
    have hn : 0 ≤ Real.exp (-cost a)*(∏ j, q^a j) :=
      mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg (fun j _ => pow_nonneg hq _))
    calc
      _ ≤ ∑ _r ∈ F a, Real.exp (-cost a)*(∏ j, q^a j) := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hrS,he⟩ := Finset.mem_filter.mp hr
        simpa only [he] using hthreshold r hrS
      _ = ((F a).card : ℝ)*(Real.exp (-cost a)*(∏ j, q^a j)) := by simp
      _ ≤ (M*Real.exp (cost a))*(Real.exp (-cost a)*(∏ j, q^a j)) :=
        mul_le_mul_of_nonneg_right (hcount a) hn
      _ = _ := by
        calc
          _ = M*(Real.exp (cost a)*Real.exp (-cost a))*(∏ j, q^a j) := by ring
          _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc
    _ = ∑ r ∈ A.biUnion F, Real.exp (-(lam r)^2/16) := by rw [hcover]
    _ = ∑ a ∈ A, ∑ r ∈ F a, Real.exp (-(lam r)^2/16) :=
      Finset.sum_biUnion hd
    _ ≤ ∑ a ∈ A, M*(∏ j, q^a j) :=
      Finset.sum_le_sum (fun a _ => hfiber a)
    _ = _ := by rw [Finset.mul_sum]

/-- A uniform count bound by profile and the corresponding threshold
decay imply the M/64 budget for every finite subset of the nonzero
records. This is independent of the cardinality of the ambient
record type. -/
theorem finite_record_lm_budget {H : Type*} {J : Type} [Fintype J] [DecidableEq J]
    (S : Finset H) (nu : H → J → ℕ) (lam : H → ℝ)
    (cost : (J → ℕ) → ℝ) (M q : ℝ)
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsmall : (Fintype.card J : ℝ)*q ≤ 1/128)
    (hnz : ∀ r ∈ S, nu r ≠ 0)
    (hcount : ∀ a : J → ℕ,
      ((S.filter (fun r => nu r = a)).card : ℝ) ≤ M*Real.exp (cost a))
    (hthreshold : ∀ r ∈ S,
      Real.exp (-(lam r)^2/16) ≤
        Real.exp (-cost (nu r)) * ∏ j, q^(nu r j)) :
    (∑ r ∈ S, Real.exp (-(lam r)^2/16)) ≤ M/64 := by
  classical
  have hz : (0 : J → ℕ) ∉ S.image nu := by
    intro h
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp h
    exact hnz r hr he
  have hhalf : (Fintype.card J : ℝ)*q ≤ 1/2 := by linarith only [hsmall]
  have hg := nonzero_profile_explicit q hq0 hq1 hhalf (S.image nu) hz
  calc
    _ ≤ M*(∑ a ∈ S.image nu, ∏ j, q^a j) :=
      finite_record_profile_mass S nu lam cost M q hM hq0 hcount hthreshold
    _ ≤ M*(2*(Fintype.card J : ℝ)*q) := mul_le_mul_of_nonneg_left hg hM
    _ ≤ M*(1/64) := by
      apply mul_le_mul_of_nonneg_left _ hM
      linarith only [hsmall]
    _ = _ := by ring

#print axioms finite_record_profile_mass
#print axioms finite_record_lm_budget

/-- The geometric profile weight, expressed exactly as an
exponential of the total number of occurrences. -/
theorem profile_geometric_exp {J : Type} [Fintype J]
    (q : ℝ) (hq : 0 < q) (a : J → ℕ) :
    (∏ j, q^a j) = Real.exp ((∑ j, (a j : ℝ))*Real.log q) := by
  classical
  have hp (n : ℕ) : Real.exp ((n : ℝ)*Real.log q) = q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih,
        Real.exp_log hq, pow_succ]
  have hs (S : Finset J) : (∏ j ∈ S, q^a j) =
      Real.exp ((∑ j ∈ S, (a j : ℝ))*Real.log q) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, add_mul,
        Real.exp_add, hp, ih]
  exact hs Finset.univ

/-- An explicit choice of threshold, rather than an assumed
exponential bound. Its square is linear in the entropy cost
and in the number of occurrences of the record. -/
noncomputable def profileLMThreshold {J : Type} [Fintype J]
    (q : ℝ) (cost : (J → ℕ) → ℝ) (a : J → ℕ) : ℝ :=
  Real.sqrt (16*(cost a - (∑ j, (a j : ℝ))*Real.log q))

theorem profile_lm_threshold_sq {J : Type} [Fintype J]
    (q : ℝ) (cost : (J → ℕ) → ℝ) (a : J → ℕ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hc : 0 ≤ cost a) :
    (profileLMThreshold q cost a)^2 =
      16*(cost a - (∑ j, (a j : ℝ))*Real.log q) := by
  have hn : 0 ≤ ∑ j, (a j : ℝ) :=
    Finset.sum_nonneg (fun j _ => Nat.cast_nonneg (a j))
  have hl : Real.log q ≤ 0 := Real.log_nonpos hq.le hq1
  unfold profileLMThreshold
  exact Real.sq_sqrt (mul_nonneg (by norm_num)
    (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hn hl).trans hc)))

theorem profile_lm_threshold_mass {J : Type} [Fintype J]
    (q : ℝ) (cost : (J → ℕ) → ℝ) (a : J → ℕ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hc : 0 ≤ cost a) :
    Real.exp (-(profileLMThreshold q cost a)^2/16) =
      Real.exp (-cost a)*(∏ j, q^a j) := by
  rw [profile_lm_threshold_sq q cost a hq hq1 hc,
    profile_geometric_exp q hq a, ← Real.exp_add]
  congr 1
  ring

/-- A concrete geometric parameter valid even for zero layers. -/
theorem profile_lm_parameter (m : ℕ) :
    let q : ℝ := 1/(128*((m : ℝ)+1))
    0 < q ∧ q < 1 ∧ (m : ℝ)*q ≤ 1/128 := by
  dsimp
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hd : 0 < 128*((m : ℝ)+1) := by linarith only [hm]
  refine ⟨div_pos (by norm_num) hd,?_,?_⟩
  · apply (div_lt_iff₀ hd).2
    linarith only [hm]
  · rw [mul_one_div]
    apply (div_le_iff₀ hd).2
    linarith only [hm]

/-- Once the count of each nonzero profile is proved, the explicit
thresholds give the desired finite-family budget without any
additional assumption about exponential decay. -/
theorem explicit_record_lm_budget {H : Type*} {J : Type} [Fintype J] [DecidableEq J]
    (S : Finset H) (nu : H → J → ℕ)
    (cost : (J → ℕ) → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hc : ∀ a, 0 ≤ cost a)
    (hnz : ∀ r ∈ S, nu r ≠ 0)
    (hcount : ∀ a : J → ℕ,
      ((S.filter (fun r => nu r = a)).card : ℝ) ≤ M*Real.exp (cost a)) :
    let q : ℝ := 1/(128*((Fintype.card J : ℝ)+1))
    (∑ r ∈ S, Real.exp (-(profileLMThreshold q cost (nu r))^2/16)) ≤ M/64 := by
  dsimp
  let q : ℝ := 1/(128*((Fintype.card J : ℝ)+1))
  obtain ⟨hq,hq1,hs⟩ := profile_lm_parameter (Fintype.card J)
  change (∑ r ∈ S, Real.exp (-(profileLMThreshold q cost (nu r))^2/16)) ≤ M/64
  apply finite_record_lm_budget S nu (fun r => profileLMThreshold q cost (nu r))
    cost M q hM hq.le hq1 hs hnz hcount
  intro r _
  exact (profile_lm_threshold_mass q cost (nu r) hq hq1.le (hc (nu r))).le

#print axioms profile_geometric_exp
#print axioms profile_lm_threshold_sq
#print axioms profile_lm_threshold_mass
#print axioms profile_lm_parameter
#print axioms explicit_record_lm_budget

/-- With an additive entropy cost, the squared threshold is
exactly a weighted sum of the layer counts. -/
theorem profile_lm_linear_sq {J : Type} [Fintype J]
    (q : ℝ) (L : J → ℝ) (a : J → ℕ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hL : ∀ j, 0 ≤ L j) :
    (profileLMThreshold q (fun b => ∑ j, (b j : ℝ)*L j) a)^2 =
      16 * ∑ j, (a j : ℝ)*(L j-Real.log q) := by
  have hc : 0 ≤ ∑ j, (a j : ℝ)*L j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hL j))
  rw [profile_lm_threshold_sq q _ a hq hq1 hc]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- No additional factor for the number of surviving records is
needed in the squared threshold budget. Profile conservation
controls the sum with the exact weights from the entropy bound. -/
theorem profile_lm_squared_budget {H : Type*} {J : Type} [Fintype J]
    (S : Finset H) (nu : H → J → ℕ) (K : J → ℕ)
    (L : J → ℝ) (q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hL : ∀ j, 0 ≤ L j)
    (hK : ∀ j, (∑ r ∈ S, nu r j) ≤ K j) :
    (∑ r ∈ S,
      (profileLMThreshold q (fun b => ∑ j, (b j : ℝ)*L j) (nu r))^2) ≤
        16 * ∑ j, (K j : ℝ)*(L j-Real.log q) := by
  have hlog : Real.log q ≤ 0 := Real.log_nonpos hq.le hq1
  calc
    _ = ∑ r ∈ S, 16 * ∑ j, (nu r j : ℝ)*(L j-Real.log q) := by
      apply Finset.sum_congr rfl
      intro r _
      exact profile_lm_linear_sq q L (nu r) hq hq1 hL
    _ = 16 * ∑ j, ∑ r ∈ S, (nu r j : ℝ)*(L j-Real.log q) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      have h : (∑ r ∈ S, (nu r j : ℝ)) ≤ (K j : ℝ) := by
        exact_mod_cast hK j
      exact mul_le_mul_of_nonneg_right h
        (sub_nonneg.mpr (hlog.trans (hL j)))

#print axioms profile_lm_linear_sq
#print axioms profile_lm_squared_budget

end PTGraphs

