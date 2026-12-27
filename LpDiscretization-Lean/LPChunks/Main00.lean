import Mathlib

/- Scalar part of the multiplier estimate in the interlaced
   projections lemma; the geometric hypotheses remain explicit. -/
theorem multiplier_bound
    (a v delta lam t : ℝ)
    (ha : a ≤ 1)
    (hv : 0 ≤ v)
    (ht : 0 < t)
    (hd : delta ≤ a * v - v^2)
    (he : lam * t = delta) :
    delta ≤ 1/4 ∧ lam ≤ 1/(4*t) := by
  have hav : a * v ≤ v := by
    simpa using mul_le_mul_of_nonneg_right ha hv
  have hs : 0 ≤ (v - 1/2)^2 := sq_nonneg _
  have hu : delta ≤ 1/4 := by
    nlinarith only [hd, hav, hs]
  refine ⟨hu, ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < 4*t)).2
  nlinarith only [he, hu]

#print axioms multiplier_bound


open scoped BigOperators

/- Projection-energy estimate, as used in "Separation of the two means".
   The supporting inequality is the hypothesis supplied by the doubled
   inclusion of the earlier projection in the later convex body. -/
theorem projection_energy_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a u v : E)
    (h : 2 * (@inner ℝ E _ (a-v) u) ≤ @inner ℝ E _ (a-v) v) :
    @inner ℝ E _ (a-v) v + ‖v-u‖^2 + ‖a-v‖^2 ≤ ‖a-u‖^2 := by
  have hx : a-u = (a-v)+(v-u) := by abel
  have he : ‖a-u‖^2 =
      ‖a-v‖^2 + 2 * (@inner ℝ E _ (a-v) (v-u)) + ‖v-u‖^2 := by
    calc
      ‖a-u‖^2 = ‖(a-v)+(v-u)‖^2 :=
        congrArg (fun z : E => ‖z‖^2) hx
      _ = _ := norm_add_sq_real _ _
  rw [inner_sub_right] at he
  linarith

#print axioms projection_energy_step

/- Finite telescoping without assuming any infinite family of estimates. -/
theorem finite_energy_telescope (energy cost : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, cost k + energy (k+1) ≤ energy k) :
    (∑ k ∈ Finset.range n, cost k) + energy n ≤ energy 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have hn := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

#print axioms finite_energy_telescope

/- Combined projection-energy estimate, including the squared increments.
   The sequence starts at zero; v (k+1) is the k-th projection in the paper.
   The supporting inequalities are explicit, not axioms. -/
theorem projection_energy_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (v : ℕ → E) (n : ℕ) (hstart : v 0 = 0)
    (h : ∀ k < n,
      2 * (@inner ℝ E _ (a-v (k+1)) (v k)) ≤
        @inner ℝ E _ (a-v (k+1)) (v (k+1))) :
    (∑ k ∈ Finset.range n,
      (@inner ℝ E _ (a-v (k+1)) (v (k+1)) +
        ‖v (k+1)-v k‖^2)) ≤ ‖a‖^2 := by
  have ht := finite_energy_telescope
    (fun k => ‖a-v k‖^2)
    (fun k => @inner ℝ E _ (a-v (k+1)) (v (k+1)) + ‖v (k+1)-v k‖^2)
    n (fun k hk => projection_energy_step a (v k) (v (k+1)) (h k hk))
  simp only [hstart, sub_zero] at ht
  have hn : 0 ≤ ‖a-v n‖^2 := sq_nonneg _
  linarith

#print axioms projection_energy_sum

/- Threshold counting, the finite counting principle behind graph degrees.
   Taking w i = |B_ji|^r and t = b^r gives the neighborhood bound. -/
theorem large_entries_count
    {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι → ℝ) (t W : ℝ)
    (ht : 0 < t) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hW : (∑ i ∈ S, w i) ≤ W) :
    ((S.filter (fun i => t ≤ w i)).card : ℝ) ≤ W / t := by
  classical
  let U := S.filter (fun i => t ≤ w i)
  change (U.card : ℝ) ≤ W / t
  have hsub : U ⊆ S := Finset.filter_subset _ _
  have h1 : (U.card : ℝ) * t ≤ ∑ i ∈ U, w i := by
    calc
      (U.card : ℝ) * t = ∑ _i ∈ U, t := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
  have h2 : (∑ i ∈ U, w i) ≤ ∑ i ∈ S, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hw i hi)
  exact (le_div_iff₀ ht).2 (h1.trans (h2.trans hW))

#print axioms large_entries_count


/- A metric projection onto a convex set supports the set at its
   minimizing point. The twice-scaled earlier point is in the later set. -/
theorem doubled_projection_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (a u v : E) (hc : Convex ℝ C) (hv : v ∈ C)
    (hmin : ‖a-v‖ = ⨅ w : C, ‖a-(w : E)‖)
    (hu : (2 : ℝ) • u ∈ C) :
    2 * (@inner ℝ E _ (a-v) u) ≤ @inner ℝ E _ (a-v) v := by
  have hs := (norm_eq_iInf_iff_real_inner_le_zero hc hv).1 hmin
    ((2 : ℝ) • u) hu
  rw [inner_sub_right, inner_smul_right] at hs
  linarith

#print axioms doubled_projection_support

/- The supporting energy is nonnegative when the body contains zero. -/
theorem projection_support_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (a v : E) (hc : Convex ℝ C) (hv : v ∈ C)
    (hmin : ‖a-v‖ = ⨅ w : C, ‖a-(w : E)‖)
    (hz : (0 : E) ∈ C) :
    0 ≤ @inner ℝ E _ (a-v) v := by
  have hs := (norm_eq_iInf_iff_real_inner_le_zero hc hv).1 hmin 0 hz
  rw [inner_sub_right, inner_zero_right] at hs
  linarith

#print axioms projection_support_nonneg

/- Energy bound from actual minimizing projections rather than an
   assumed supporting inequality. C k is the k-th dilated body. -/
theorem metric_projection_energy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (v : ℕ → E) (C : ℕ → Set E) (n : ℕ)
    (hstart : v 0 = 0) (ha : ‖a‖ ≤ 1)
    (hc : ∀ k < n, Convex ℝ (C k))
    (hv : ∀ k < n, v (k+1) ∈ C k)
    (hm : ∀ k < n, ‖a-v (k+1)‖ = ⨅ w : C k, ‖a-(w : E)‖)
    (hd : ∀ k < n, (2 : ℝ) • v k ∈ C k) :
    (∑ k ∈ Finset.range n,
      (@inner ℝ E _ (a-v (k+1)) (v (k+1)) +
        ‖v (k+1)-v k‖^2)) ≤ 1 := by
  have h := projection_energy_sum a v n hstart (fun k hk =>
    doubled_projection_support (C k) a (v k) (v (k+1))
      (hc k hk) (hv k hk) (hm k hk) (hd k hk))
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg _
  have hs : ‖a‖^2 ≤ 1 := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)]
  exact h.trans hs

#print axioms metric_projection_energy

/- Two-sided support estimate for an earlier point x, when both scaled
   signs of x belong to the later convex body. -/
theorem projection_scaled_abs_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (a x v : E) (t : ℝ) (ht : 0 < t)
    (hc : Convex ℝ C) (hv : v ∈ C)
    (hm : ‖a-v‖ = ⨅ w : C, ‖a-(w : E)‖)
    (hp : t • x ∈ C) (hn : t • (-x) ∈ C) :
    |@inner ℝ E _ (a-v) x| ≤ @inner ℝ E _ (a-v) v / t := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hv).1 hm
  have h1 := h (t • x) hp
  have h2 := h (t • (-x)) hn
  rw [inner_sub_right, inner_smul_right] at h1
  rw [inner_sub_right, inner_smul_right, inner_neg_right] at h2
  apply (le_div_iff₀ ht).2
  by_cases hx : 0 ≤ @inner ℝ E _ (a-v) x
  · rw [abs_of_nonneg hx]
    nlinarith only [h1]
  · rw [abs_of_neg (lt_of_not_ge hx)]
    nlinarith only [h2]

#print axioms projection_scaled_abs_support

/- The geometric factor in the mixed-increment estimate. L k denotes
   the even radius, so successive L's have ratio four. -/
theorem even_odd_radius_sum (L : ℕ → ℝ) (n : ℕ)
    (h0 : 0 ≤ L 0) (hr : ∀ k, L (k+1) = 4 * L k) :
    (∑ j ∈ Finset.range n, 3 * L j) ≤ L n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Finset.sum_range_succ, hr n]
    linarith

#print axioms even_odd_radius_sum

/- Exact expansion of the squared norm of a sum of increments. -/
theorem increment_norm_sq_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℕ → E) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, b k‖^2 =
      (∑ k ∈ Finset.range n, ‖b k‖^2) +
      2 * (∑ k ∈ Finset.range n,
        ∑ j ∈ Finset.range k, @inner ℝ E _ (b j) (b k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have hinner : ∀ k : ℕ,
        @inner ℝ E _ (∑ j ∈ Finset.range k, b j) (b n) =
          ∑ j ∈ Finset.range k, @inner ℝ E _ (b j) (b n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        simp only [Finset.sum_range_succ, inner_add_left, ihk]
    rw [norm_add_sq_real, ih, hinner n]
    ring

#print axioms increment_norm_sq_identity

/- Separation of the two means. The two explicit budgets are the
   diagonal and mixed-increment estimates established in the article. -/
theorem interlaced_mean_separation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℕ → E) (n : ℕ) (hn : 0 < n)
    (hd : (∑ k ∈ Finset.range n, ‖b k‖^2) ≤ 1)
    (hc : (∑ k ∈ Finset.range n,
        ∑ j ∈ Finset.range k, @inner ℝ E _ (b j) (b k)) ≤ 1) :
    ‖(1 / (2 * (n : ℝ))) • (∑ k ∈ Finset.range n, b k)‖ ≤
      Real.sqrt 3 / (2 * (n : ℝ)) := by
  have hi := increment_norm_sq_identity b n
  have hs : ‖∑ k ∈ Finset.range n, b k‖^2 ≤ 3 := by linarith
  have hroot : ‖∑ k ∈ Finset.range n, b k‖ ≤ Real.sqrt 3 := by
    have hsq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    have hnrm : 0 ≤ ‖∑ k ∈ Finset.range n, b k‖ := norm_nonneg _
    have hrt := Real.sqrt_nonneg 3
    nlinarith
  have hpos : 0 < (2 * (n : ℝ)) := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (2 * (n : ℝ)))]
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hroot hpos.le

#print axioms interlaced_mean_separation


/- Splitting an even finite interval into consecutive pairs. -/
theorem paired_real_sum (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1))) =
      ∑ k ∈ Finset.range (2*n), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (∑ k ∈ Finset.range (2*n), f k) + (f (2*n) + f (2*n+1)) := by
        rw [Finset.sum_range_succ, ih]
      _ = _ := by
        have he : 2 * (n+1) = (2*n+1)+1 := by omega
        rw [he, Finset.sum_range_succ, Finset.sum_range_succ]
        ring

#print axioms paired_real_sum

/- The diagonal and support-energy budgets follow from a single
   nonnegative energy budget; no independence of the increments is used. -/
theorem paired_energy_budgets (delta inc : ℕ → ℝ) (n : ℕ)
    (hd : ∀ k < 2*n, 0 ≤ delta k) (hi : ∀ k < 2*n, 0 ≤ inc k)
    (h : (∑ k ∈ Finset.range (2*n), (delta k + inc k)) ≤ 1) :
    (∑ j ∈ Finset.range n, inc (2*j+1)) ≤ 1 ∧
      (∑ j ∈ Finset.range n, (delta (2*j) + delta (2*j+1))) ≤ 1 := by
  have ht := paired_real_sum (fun k => delta k + inc k) n
  have hp : (∑ j ∈ Finset.range n,
      ((delta (2*j) + inc (2*j)) + (delta (2*j+1) + inc (2*j+1)))) ≤ 1 :=
    ht.trans_le h
  refine ⟨?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum ?_) hp
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h0 : 2*j < 2*n := by omega
    have h1 : 2*j+1 < 2*n := by omega
    linarith [hd (2*j) h0, hd (2*j+1) h1, hi (2*j) h0]
  · refine le_trans (Finset.sum_le_sum ?_) hp
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h0 : 2*j < 2*n := by omega
    have h1 : 2*j+1 < 2*n := by omega
    linarith [hi (2*j) h0, hi (2*j+1) h1]

#print axioms paired_energy_budgets

/- Rewrite the mixed increment as four scalar products with
   later normal vectors. Each of the four support bounds is retained. -/
theorem mixed_projection_increment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a p q x y : E) (A B D F : ℝ)
    (h1 : |@inner ℝ E _ (a-x) p| ≤ A*D)
    (h2 : |@inner ℝ E _ (a-x) q| ≤ B*D)
    (h3 : |@inner ℝ E _ (a-y) p| ≤ A*F)
    (h4 : |@inner ℝ E _ (a-y) q| ≤ B*F) :
    |@inner ℝ E _ (q-p) (y-x)| ≤ (A+B)*(D+F) := by
  have he : y-x = (a-x)-(a-y) := by abel
  rw [he, real_inner_comm, inner_sub_left, inner_sub_right, inner_sub_right]
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have h4' := abs_le.mp h4
  apply abs_le.mpr
  constructor <;> linarith

#print axioms mixed_projection_increment

/- Geometric summation of the mixed products, with the exact constant
   one from the paired support-energy budget. -/
theorem geometric_mixed_budget
    (L d e : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (n : ℕ)
    (hL : ∀ k, 0 < L k) (hr : ∀ k, L (k+1) = 4*L k)
    (hd : ∀ k < n, 0 ≤ d k) (he : ∀ k < n, 0 ≤ e k)
    (hc : ∀ k < n, ∀ j < k,
      c j k ≤ (3*L j)*(d k/L k + e k/(2*L k)))
    (hb : (∑ k ∈ Finset.range n, (d k + e k)) ≤ 1) :
    (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, c j k) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum ?_) hb
  intro k hk
  have hk' := Finset.mem_range.mp hk
  let t := d k/L k + e k/(2*L k)
  have ht : 0 ≤ t := by
    dsimp [t]
    exact add_nonneg (div_nonneg (hd k hk') (hL k).le)
      (div_nonneg (he k hk') (mul_nonneg (by norm_num) (hL k).le))
  calc
    (∑ j ∈ Finset.range k, c j k) ≤
        ∑ j ∈ Finset.range k, (3*L j)*t :=
      Finset.sum_le_sum (fun j hj => hc k hk' j (Finset.mem_range.mp hj))
    _ = (∑ j ∈ Finset.range k, 3*L j)*t := by rw [Finset.sum_mul]
    _ ≤ L k*t :=
      mul_le_mul_of_nonneg_right (even_odd_radius_sum L k (hL 0).le hr) ht
    _ = d k + e k/2 := by
      dsimp [t]
      field_simp [ne_of_gt (hL k)]
      ring
    _ ≤ d k + e k := by linarith [he k hk']

#print axioms geometric_mixed_budget

/- Connect the scaled sum of increments to the actual difference
   of the odd and even arithmetic means. -/
theorem paired_mean_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℕ → E) (n : ℕ) :
    (1 / (2*(n : ℝ))) • (∑ j ∈ Finset.range n, (v (2*j+2)-v (2*j+1))) =
      (1/2 : ℝ) •
        ((1/(n : ℝ)) • (∑ j ∈ Finset.range n, v (2*j+2)) -
         (1/(n : ℝ)) • (∑ j ∈ Finset.range n, v (2*j+1))) := by
  rw [Finset.sum_sub_distrib, smul_sub, smul_sub, smul_smul, smul_smul]
  have h : (1 : ℝ)/(2*(n : ℝ)) = (1/2)*(1/(n : ℝ)) := by
    rw [one_div_mul_one_div]
  rw [h]

#print axioms paired_mean_identity

/- Separation of the paired means using one total energy budget and
   the four-scale mixed estimates; the diagonal and mixed budgets are
   now derived rather than postulated separately. -/
theorem separation_from_paired_energy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℕ → E) (delta L : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hL : ∀ k, 0 < L k) (hr : ∀ k, L (k+1) = 4*L k)
    (hd : ∀ k < 2*n, 0 ≤ delta k)
    (henergy : (∑ k ∈ Finset.range (2*n),
      (delta k + ‖v (k+1)-v k‖^2)) ≤ 1)
    (hmix : ∀ k < n, ∀ j < k,
      @inner ℝ E _ (v (2*j+2)-v (2*j+1)) (v (2*k+2)-v (2*k+1)) ≤
        (3*L j)*(delta (2*k)/L k + delta (2*k+1)/(2*L k))) :
    ‖(1/2 : ℝ) •
        ((1/(n : ℝ)) • (∑ j ∈ Finset.range n, v (2*j+2)) -
         (1/(n : ℝ)) • (∑ j ∈ Finset.range n, v (2*j+1)))‖ ≤
      Real.sqrt 3/(2*(n : ℝ)) := by
  have hb := paired_energy_budgets delta (fun k => ‖v (k+1)-v k‖^2) n hd
    (fun k _ => sq_nonneg _) henergy
  let b := fun j => v (2*j+2)-v (2*j+1)
  have hm := geometric_mixed_budget L (fun k => delta (2*k))
    (fun k => delta (2*k+1)) (fun j k => @inner ℝ E _ (b j) (b k)) n hL hr
      (fun k hk => hd (2*k) (by omega))
      (fun k hk => hd (2*k+1) (by omega)) hmix hb.2
  rw [← paired_mean_identity v n]
  exact interlaced_mean_separation b n hn hb.1 hm

#print axioms separation_from_paired_energy


/- Support estimate in radius form: the two signed dilations are
   members of the later body. -/
theorem radius_support_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (a x v : E) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (hc : Convex ℝ C) (hv : v ∈ C)
    (hm : ‖a-v‖ = ⨅ w : C, ‖a-(w : E)‖)
    (hp : (B/A) • x ∈ C) (hn : (B/A) • (-x) ∈ C) :
    |@inner ℝ E _ (a-v) x| ≤ A * (@inner ℝ E _ (a-v) v / B) := by
  have h := projection_scaled_abs_support C a x v (B/A)
    (div_pos hB hA) hc hv hm hp hn
  have he : (@inner ℝ E _ (a-v) v) / (B/A) =
      A * (@inner ℝ E _ (a-v) v / B) := by
    field_simp [ne_of_gt hA, ne_of_gt hB]
    ring
  exact h.trans_eq he

#print axioms radius_support_bound

/- The four mixed support estimates now follow from signed radius
   inclusions, not from assumed scalar product bounds. -/
theorem mixed_from_radius_inclusions
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C D : Set E) (a p q x y : E) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (hc : Convex ℝ C) (hd : Convex ℝ D)
    (hx : x ∈ C) (hy : y ∈ D)
    (hmx : ‖a-x‖ = ⨅ w : C, ‖a-(w : E)‖)
    (hmy : ‖a-y‖ = ⨅ w : D, ‖a-(w : E)‖)
    (hp : ∀ z ∈ ({p, -p} : Set E), (B/A) • z ∈ C)
    (hq : ∀ z ∈ ({q, -q} : Set E), (B/(2*A)) • z ∈ C)
    (hp' : ∀ z ∈ ({p, -p} : Set E), ((2*B)/A) • z ∈ D)
    (hq' : ∀ z ∈ ({q, -q} : Set E), ((2*B)/(2*A)) • z ∈ D) :
    |@inner ℝ E _ (q-p) (y-x)| ≤
      (3*A)*(@inner ℝ E _ (a-x) x / B +
        @inner ℝ E _ (a-y) y / (2*B)) := by
  have h2A : 0 < 2*A := by positivity
  have h2B : 0 < 2*B := by positivity
  have h1 := radius_support_bound C a p x A B hA hB hc hx hmx
    (hp p (by simp)) (hp (-p) (by simp))
  have h2 := radius_support_bound C a q x (2*A) B h2A hB hc hx hmx
    (hq q (by simp)) (hq (-q) (by simp))
  have h3 := radius_support_bound D a p y A (2*B) hA h2B hd hy hmy
    (hp' p (by simp)) (hp' (-p) (by simp))
  have h4 := radius_support_bound D a q y (2*A) (2*B) h2A h2B hd hy hmy
    (hq' q (by simp)) (hq' (-q) (by simp))
  have h := mixed_projection_increment a p q x y A (2*A)
    (@inner ℝ E _ (a-x) x / B) (@inner ℝ E _ (a-y) y / (2*B))
    h1 h2 h3 h4
  convert h using 1
  ring

#print axioms mixed_from_radius_inclusions

/- Signed dilations follow from membership in nested symmetric
   undilated bodies. This avoids assuming the four inclusions separately. -/
theorem nested_signed_radius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K H : Set E) (A B : ℝ) (x : E)
    (_hA : 0 < A) (hsub : K ⊆ H)
    (hsym : ∀ z ∈ H, -z ∈ H)
    (hx : (1/A) • x ∈ K) :
    ∀ z ∈ ({x, -x} : Set E), (B/A) • z ∈ (fun w : E => B • w) '' H := by
  have he : B * (1/A) = B/A := by ring
  have hm : (1/A) • x ∈ H := hsub hx
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hz | hz
  · rw [hz]
    refine ⟨(1/A) • x, hm, ?_⟩
    change B • ((1/A) • x) = (B/A) • x
    rw [smul_smul, he]
  · rw [hz]
    refine ⟨(1/A) • (-x), ?_, ?_⟩
    · rw [smul_neg]
      exact hsym _ hm
    · change B • ((1/A) • (-x)) = (B/A) • (-x)
      rw [smul_smul, he]

#print axioms nested_signed_radius

/- Normalization of a point in a dilated body. -/
theorem normalized_radius_member
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (R : ℝ) (x : E) (hR : 0 < R)
    (hx : x ∈ (fun w : E => R • w) '' K) :
    (1/R) • x ∈ K := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [smul_smul, one_div_mul_cancel (ne_of_gt hR), one_smul]
  exact hw

#print axioms normalized_radius_member

/- The mixed estimate for a nested sequence of symmetric bodies,
   with radii doubling at each step. -/
theorem nested_projection_mixed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℕ → Set E) (R : ℕ → ℝ) (a : E) (v : ℕ → E)
    (hR : ∀ m, 0 < R m) (hr : ∀ m, R (m+1) = 2*R m)
    (hmono : Monotone K) (hsym : ∀ m z, z ∈ K m → -z ∈ K m)
    (hc : ∀ m, Convex ℝ ((fun w : E => R m • w) '' K m))
    (hv : ∀ m, v (m+1) ∈ (fun w : E => R m • w) '' K m)
    (hm : ∀ m, ‖a-v (m+1)‖ =
      ⨅ w : ((fun w : E => R m • w) '' K m), ‖a-(w : E)‖)
    (j k : ℕ) (hjk : j < k) :
    |@inner ℝ E _ (v (2*j+2)-v (2*j+1)) (v (2*k+2)-v (2*k+1))| ≤
      (3*R (2*j))*(@inner ℝ E _ (a-v (2*k+1)) (v (2*k+1))/R (2*k) +
        @inner ℝ E _ (a-v (2*k+2)) (v (2*k+2))/(2*R (2*k))) := by
  have hj := normalized_radius_member (K (2*j)) (R (2*j)) (v (2*j+1))
    (hR _) (hv _)
  have hj' := normalized_radius_member (K (2*j+1)) (R (2*j+1)) (v (2*j+2))
    (hR _) (hv _)
  have h1 := nested_signed_radius (K (2*j)) (K (2*k)) (R (2*j)) (R (2*k))
    (v (2*j+1)) (hR _) (hmono (by omega)) (hsym _) hj
  have h2 := nested_signed_radius (K (2*j+1)) (K (2*k)) (R (2*j+1)) (R (2*k))
    (v (2*j+2)) (hR _) (hmono (by omega)) (hsym _) hj'
  have h3 := nested_signed_radius (K (2*j)) (K (2*k+1)) (R (2*j)) (R (2*k+1))
    (v (2*j+1)) (hR _) (hmono (by omega)) (hsym _) hj
  have h4 := nested_signed_radius (K (2*j+1)) (K (2*k+1)) (R (2*j+1)) (R (2*k+1))
    (v (2*j+2)) (hR _) (hmono (by omega)) (hsym _) hj'
  have hc' := hc (2*k+1)
  have hv' := hv (2*k+1)
  have hm' := hm (2*k+1)
  rw [hr (2*j)] at h2 h4
  rw [hr (2*k)] at h3 h4 hc' hv' hm'
  exact mixed_from_radius_inclusions _ _ a _ _ _ _ _ _
    (hR _) (hR _) (hc _) hc' (hv _) hv' (hm _) hm' h1 h2 h3 h4

#print axioms nested_projection_mixed


/- Manuscript lemma ellipsoid: finite covariance-to-distortion argument.
   Here T is the matrix of a Euclidean norm, written as q(x)^2 =
   sum_l (sum_j T l j * x j)^2. The sphere second-moment integration
   and the infimum over isomorphisms still need to be formalized. -/
theorem ellipsoid_covariance_sum (M k : ℕ)
    (v : Fin M → Fin k → ℝ) (T : Fin k → Fin k → ℝ) (C : ℝ)
    (hCov : ∀ z : Fin k → ℝ,
      (∑ i : Fin M, (∑ j : Fin k, z j * v i j)^2) ≤
        C * (∑ j : Fin k, (z j)^2)) :
    (∑ i : Fin M, ∑ l : Fin k, (∑ j : Fin k, T l j * v i j)^2) ≤
      C * (∑ l : Fin k, ∑ j : Fin k, (T l j)^2) := by
  calc
    _ = ∑ l : Fin k, ∑ i : Fin M, (∑ j : Fin k, T l j * v i j)^2 :=
      Finset.sum_comm
    _ ≤ ∑ l : Fin k, C * (∑ j : Fin k, (T l j)^2) :=
      Finset.sum_le_sum (fun l _ => hCov (T l))
    _ = _ := by rw [Finset.mul_sum]

#print axioms ellipsoid_covariance_sum

/- Deterministic distortion bound for every comparison Euclidean norm.
   hTrace is precisely the sphere integration inequality in the paper;
   hCov is the covariance order in its equivalent quadratic-form form. -/
theorem ellipsoid_distortion_lower (M k : ℕ)
    (v : Fin M → Fin k → ℝ) (T : Fin k → Fin k → ℝ)
    (f : Fin M → ℝ) (A eta I D : ℝ)
    (hM : 0 < M) (hk : 0 < k)
    (hA : 0 < A) (heta : 0 ≤ eta) (hI : 0 < I)
    (hf : ∀ i, A ≤ f i)
    (hcompare : ∀ i, (f i)^2 ≤ D^2 *
      (∑ l : Fin k, (∑ j : Fin k, T l j * v i j)^2))
    (hCov : ∀ z : Fin k → ℝ,
      (∑ i : Fin M, (∑ j : Fin k, z j * v i j)^2) ≤
        ((1+eta)*(M : ℝ)/(k : ℝ)) * (∑ j : Fin k, (z j)^2))
    (hTrace : (∑ l : Fin k, ∑ j : Fin k, (T l j)^2) ≤ (k : ℝ)*I) :
    A^2 / ((1+eta)*I) ≤ D^2 := by
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let C : ℝ := (1+eta)*(M : ℝ)/(k : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hden : 0 < (1+eta)*I := by positivity
  have hpoint (i : Fin M) : A^2 ≤ D^2 *
      (∑ l : Fin k, (∑ j : Fin k, T l j * v i j)^2) := by
    have hn : 0 ≤ f i := le_trans hA.le (hf i)
    have hs : A^2 ≤ (f i)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hf i)) (add_nonneg hn hA.le)]
    exact hs.trans (hcompare i)
  have hsum := ellipsoid_covariance_sum M k v T C hCov
  have hscale : C * ((k : ℝ)*I) = (M : ℝ)*((1+eta)*I) := by
    dsimp [C]
    field_simp [ne_of_gt hkR]
    ring
  have htotal : (M : ℝ)*A^2 ≤ (M : ℝ)*(D^2*((1+eta)*I)) := by
    calc
      _ = ∑ _i : Fin M, A^2 := by simp
      _ ≤ ∑ i : Fin M, D^2 *
          (∑ l : Fin k, (∑ j : Fin k, T l j * v i j)^2) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = D^2 * (∑ i : Fin M, ∑ l : Fin k,
          (∑ j : Fin k, T l j * v i j)^2) := by rw [Finset.mul_sum]
      _ ≤ D^2 * (C * (∑ l : Fin k, ∑ j : Fin k, (T l j)^2)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg D)
      _ ≤ D^2 * (C * ((k : ℝ)*I)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTrace hC) (sq_nonneg D)
      _ = _ := by rw [hscale]; ring
  have hlast : A^2 ≤ D^2*((1+eta)*I) :=
    (mul_le_mul_left hMR).mp htotal
  exact (div_le_iff₀ hden).2 hlast

#print axioms ellipsoid_distortion_lower


/- Complete abstract geometric separation from the original hypotheses
   on symmetric nested bodies and doubling radii. No diagonal or mixed
   energy estimate is assumed. The concrete K_m(theta) remain to be
   instantiated in the manuscript. -/
theorem nested_projection_separation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℕ → Set E) (R : ℕ → ℝ) (a : E) (v : ℕ → E) (n : ℕ)
    (hn : 0 < n) (ha : ‖a‖ ≤ 1) (hstart : v 0 = 0)
    (hR : ∀ m, 0 < R m) (hr : ∀ m, R (m+1) = 2*R m)
    (hmono : Monotone K) (hsym : ∀ m z, z ∈ K m → -z ∈ K m)
    (hz : ∀ m, (0 : E) ∈ K m)
    (hc : ∀ m, Convex ℝ ((fun w : E => R m • w) '' K m))
    (hv : ∀ m, v (m+1) ∈ (fun w : E => R m • w) '' K m)
    (hm : ∀ m, ‖a-v (m+1)‖ =
      ⨅ w : ((fun w : E => R m • w) '' K m), ‖a-(w : E)‖) :
    ‖(1/2 : ℝ) •
        ((1/(n : ℝ)) • (∑ j ∈ Finset.range n, v (2*j+1)) -
         (1/(n : ℝ)) • (∑ j ∈ Finset.range n, v (2*j+2)))‖ ≤
      Real.sqrt 3/(2*(n : ℝ)) := by
  let C := fun m => (fun w : E => R m • w) '' K m
  let delta := fun k => @inner ℝ E _ (a-v (k+1)) (v (k+1))
  have hzero : ∀ m, (0 : E) ∈ C m := by
    intro m
    exact ⟨0, hz m, by simp⟩
  have hd : ∀ k < 2*n, (2 : ℝ) • v k ∈ C k := by
    intro k _
    cases k with
    | zero => simpa [hstart] using hzero 0
    | succ k =>
      obtain ⟨w, hw, he⟩ := hv k
      have he' : R k • w = v (k+1) := he
      refine ⟨w, hmono (Nat.le_succ k) hw, ?_⟩
      change R (k+1) • w = (2 : ℝ) • v (k+1)
      rw [hr k, mul_smul, he']
  have henergy := metric_projection_energy a v C (2*n) hstart ha
    (fun k _ => hc k) (fun k _ => hv k) (fun k _ => hm k) hd
  have hnonneg : ∀ k < 2*n, 0 ≤ delta k := by
    intro k _
    exact projection_support_nonneg (C k) a (v (k+1)) (hc k) (hv k) (hm k) (hzero k)
  have hscale : ∀ k : ℕ, R (2*(k+1)) = 4*R (2*k) := by
    intro k
    have he : 2*(k+1) = (2*k+1)+1 := by omega
    rw [he, hr (2*k+1), hr (2*k)]
    ring
  have hmix := fun k (_ : k < n) j (hj : j < k) =>
    le_trans (le_abs_self (@inner ℝ E _ (v (2*j+2)-v (2*j+1))
      (v (2*k+2)-v (2*k+1)))) (nested_projection_mixed K R a v hR hr hmono hsym hc hv hm j k hj)
  have hs := separation_from_paired_energy v delta (fun k => R (2*k)) n hn
    (fun k => hR _) hscale hnonneg henergy hmix
  rw [← neg_sub, smul_neg, norm_neg]
  exact hs

#print axioms nested_projection_separation

/- Passing to the infimum of squared admissible distortions:
   all admissible comparison norms must satisfy the lower bound. -/
theorem ellipsoid_infimum_lower (S : Set ℝ) (A eta I : ℝ)
    (hS : S.Nonempty) (h : ∀ d ∈ S, A^2 / ((1+eta)*I) ≤ d) :
    A^2 / ((1+eta)*I) ≤ sInf S := by
  exact le_csInf hS h

#print axioms ellipsoid_infimum_lower

