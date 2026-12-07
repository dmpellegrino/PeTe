import Mathlib

/-!
First algebraic layer of Bennett_Conjecture_Layout_PT-1.tex,
lines 96–118 and 131–132. No assertions about summing operators yet.
-/
namespace Bennett

def numerator (p q : ℝ) : ℝ := 2*p + p*q - 2*q
noncomputable def r0 (p q : ℝ) : ℝ := p * numerator p q / (2*(p-1)*(q-p))
noncomputable def s0 (p q : ℝ) : ℝ := numerator p q / ((p-1)*q)

theorem numerator_pos {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    0 < numerator p q := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h1 : 0 < p * (2-q) := mul_pos hp0 (by linarith)
  have h2 : 0 < (p-1)*q := mul_pos (by linarith) hq0
  unfold numerator
  nlinarith only [h1, h2]

theorem critical_first {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    1/r0 p q = 1/p + 1/s0 p q - 1 := by
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hpm : p-1 ≠ 0 := by linarith
  have hqp : q-p ≠ 0 := by linarith
  have hn : numerator p q ≠ 0 := ne_of_gt (numerator_pos hp hpq hq)
  unfold r0 s0
  field_simp [hp0, hq0, hpm, hqp, hn]
  unfold numerator
  ring

theorem critical_second {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    s0 p q / (2*r0 p q) + 1/q = 1/p := by
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hpm : p-1 ≠ 0 := by linarith
  have hqp : q-p ≠ 0 := by linarith
  have hn : numerator p q ≠ 0 := ne_of_gt (numerator_pos hp hpq hq)
  unfold r0 s0
  field_simp [hp0, hq0, hpm, hqp, hn]
  unfold numerator
  ring

theorem s0_gt_two {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    2 < s0 p q := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hd : 0 < (p-1)*q := mul_pos (by linarith) hq0
  unfold s0 numerator
  apply (lt_div_iff₀ hd).2
  nlinarith only [mul_pos hp0 (show 0 < 2-q by linarith)]

theorem s0_lt_conjugate {p q : ℝ} (hp : 1 < p) (hpq : p < q) (_hq : q < 2) :
    s0 p q < p/(p-1) := by
  have hpm : 0 < p-1 := by linarith
  have hq0 : 0 < q := by linarith
  have hd : 0 < (p-1)*q := mul_pos hpm hq0
  unfold s0 numerator
  apply (div_lt_div_iff₀ hd hpm).2
  have hh : 0 < (p-1)*(q-p) := mul_pos hpm (by linarith)
  nlinarith only [hh]

theorem r0_gt_s0 {p q : ℝ} (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    s0 p q < r0 p q := by
  have hpm : 0 < p-1 := by linarith
  have hqp : 0 < q-p := by linarith
  have hq0 : 0 < q := by linarith
  have hn : 0 < numerator p q := numerator_pos hp hpq hq
  have hd : 0 < (p-1)*q := mul_pos hpm hq0
  have he : 0 < 2*(p-1)*(q-p) := mul_pos (mul_pos (by norm_num) hpm) hqp
  unfold s0 r0
  apply (div_lt_div_iff₀ hd he).2
  have hh : 0 < numerator p q * (p-1) * numerator p q :=
    mul_pos (mul_pos hn hpm) hn
  unfold numerator at hh ⊢
  nlinarith only [hh]

#print axioms numerator_pos
#print axioms critical_first
#print axioms critical_second
#print axioms s0_gt_two
#print axioms s0_lt_conjugate
#print axioms r0_gt_s0

end Bennett


/-! Deterministic Gaussian-comparison layer: equation (tensor-increments).
Finite real coordinate spaces, including zero vectors and empty index sets. -/
namespace Bennett

open scoped BigOperators

noncomputable def sqNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, (v i)^2

noncomputable def norm2 {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (sqNorm v)

noncomputable def dot {ι : Type*} [Fintype ι] (v w : ι → ℝ) : ℝ :=
  ∑ i, v i * w i

theorem sqNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ sqNorm v := by
  unfold sqNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem norm2_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (norm2 v)^2 = sqNorm v := by
  exact Real.sq_sqrt (sqNorm_nonneg v)

theorem dot_le_norm2 {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    dot v w ≤ norm2 v * norm2 w := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  change (dot v w)^2 ≤ sqNorm v * sqNorm w at hc
  have he : (norm2 v * norm2 w)^2 = sqNorm v * sqNorm w := by
    rw [mul_pow, norm2_sq, norm2_sq]
  have hn : 0 ≤ norm2 v * norm2 w :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_contra! hh
  have hpos : 0 < (dot v w - norm2 v * norm2 w) *
      (dot v w + norm2 v * norm2 w) :=
    mul_pos (sub_pos.mpr hh) (by linarith)
  nlinarith only [hpos, hc, he]

theorem scaled_sub_sq {ι : Type*} [Fintype ι] (v w : ι → ℝ) (a b : ℝ) :
    (∑ i, (a * v i - b * w i)^2) =
      a^2 * sqNorm v + b^2 * sqNorm w - (2*a*b) * dot v w := by
  calc
    _ = ∑ i, (a^2 * (v i)^2 + b^2 * (w i)^2 - (2*a*b) * (v i*w i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      unfold sqNorm dot
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem tensor_sub_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v v' : ι → ℝ) (w w' : κ → ℝ) :
    (∑ i, ∑ j, (v i*w j - v' i*w' j)^2) =
      sqNorm v * sqNorm w + sqNorm v' * sqNorm w' -
        2 * dot v v' * dot w w' := by
  calc
    _ = ∑ i, ((v i)^2 * sqNorm w + (v' i)^2 * sqNorm w' -
        (2*(v i*v' i)) * dot w w') := by
      apply Finset.sum_congr rfl
      intro i _
      rw [scaled_sub_sq w w' (v i) (v' i)]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      rfl

/-- Exact coordinate formulation of the manuscript's tensor-increments inequality.
No division by vector norms: zero vectors are covered directly. -/
theorem tensor_increments {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v v' : ι → ℝ) (w w' : κ → ℝ) :
    (∑ i, ∑ j, (v i*w j - v' i*w' j)^2) ≤
      (∑ i, (norm2 w * v i - norm2 w' * v' i)^2) +
      (∑ j, (norm2 v * w j - norm2 v' * w' j)^2) := by
  rw [tensor_sub_sq, scaled_sub_sq, scaled_sub_sq]
  have hv := dot_le_norm2 v v'
  have hw := dot_le_norm2 w w'
  have hp := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw)
  have hs := sq_nonneg (norm2 v * norm2 w - norm2 v' * norm2 w')
  rw [← norm2_sq v, ← norm2_sq v', ← norm2_sq w, ← norm2_sq w']
  nlinarith only [hp, hs]

#print axioms sqNorm_nonneg
#print axioms norm2_sq
#print axioms dot_le_norm2
#print axioms scaled_sub_sq
#print axioms tensor_sub_sq
#print axioms tensor_increments

end Bennett


/-! Blockwise increment domination and scale estimates from Proposition corner. -/
namespace Bennett
open scoped BigOperators

/-- Sum the tensor increment inequality over possibly different finite blocks,
with squared real weights. This is the deterministic increment comparison
required before applying Sudakov–Fernique. -/
theorem weighted_block_increments {B : Type*} [Fintype B]
    {I J : B → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    (c : B → ℝ) (v v' : (b : B) → I b → ℝ)
    (w w' : (b : B) → J b → ℝ) :
    (∑ b, (c b)^2 * (∑ i, ∑ j, (v b i * w b j - v' b i * w' b j)^2)) ≤
      ∑ b, (c b)^2 *
        ((∑ i, (norm2 (w b) * v b i - norm2 (w' b) * v' b i)^2) +
         (∑ j, (norm2 (v b) * w b j - norm2 (v' b) * w' b j)^2)) := by
  apply Finset.sum_le_sum
  intro b _
  exact mul_le_mul_of_nonneg_left
    (tensor_increments (v b) (v' b) (w b) (w' b)) (sq_nonneg (c b))

/-- The exact two-sided per-level scale bound preceding (coefficient-lower).
Here g*P=N and the hypotheses on S are the manuscript's ceiling bounds.
The combinatorial construction of the blocks is not assumed proved here. -/
theorem block_scale_bounds (g P S d σ : ℝ)
    (hg : 0 < g) (hP : 0 < P) (hd : 0 ≤ d) (hσ : 0 < σ)
    (hS₁ : P ^ (2*σ) ≤ S) (hS₂ : S ≤ 2 * P ^ (2*σ)) :
    (2 : ℝ) ^ (-d/(2*σ)) * (g*P)^(-d) ≤
      g^(-d) * S^(-d/(2*σ)) ∧
    g^(-d) * S^(-d/(2*σ)) ≤ (g*P)^(-d) := by
  have ha : -d/(2*σ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hd) (by positivity)
  have hpw : 0 < P ^ (2*σ) := Real.rpow_pos_of_pos hP _
  have hs : 0 < S := lt_of_lt_of_le hpw hS₁
  have he : (2*σ)*(-d/(2*σ)) = -d := by
    field_simp [ne_of_gt hσ]
    ring
  have hpow : (P ^ (2*σ)) ^ (-d/(2*σ)) = P^(-d) := by
    rw [← Real.rpow_mul hP.le, he]
  have hupper := Real.rpow_le_rpow_of_nonpos hpw hS₁ ha
  have hlower := Real.rpow_le_rpow_of_nonpos hs hS₂ ha
  rw [hpow] at hupper
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hpw.le, hpow] at hlower
  have hgpow : 0 ≤ g^(-d) := Real.rpow_nonneg hg.le _
  rw [Real.mul_rpow hg.le hP.le]
  constructor
  · calc
      _ = g^(-d) * ((2 : ℝ)^(-d/(2*σ)) * P^(-d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower hgpow
  · exact mul_le_mul_of_nonneg_left hupper hgpow

/-- Summing uniform per-level coefficient lower bounds in Q-power form.
This is the summation step in (coefficient-lower), before taking the Qth root. -/
theorem level_power_sum_lower (L : ℕ) (Q K : ℝ) (a : Fin L → ℝ)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) (ha : ∀ i, K ≤ a i) :
    (L : ℝ) * K^Q ≤ ∑ i, (a i)^Q := by
  calc
    _ = ∑ _i : Fin L, K^Q := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => Real.rpow_le_rpow hK (ha i) hQ

#print axioms weighted_block_increments
#print axioms block_scale_bounds
#print axioms level_power_sum_lower

end Bennett


/-! Concrete dyadic scales and the deterministic coefficient lower bound. -/
namespace Bennett
open scoped BigOperators

/-- The dyadic parameters in (block-scales) multiply to N exactly. -/
theorem dyadic_block_size (L : ℕ) (l : Fin L) :
    (2 : ℕ)^l.val * 2^(2*L-l.val) = 2^(2*L) := by
  rw [← pow_add]
  congr 1
  omega

/-- The ceiling bound used to control S_l. -/
theorem ceiling_scale_bounds (x : ℝ) (hx : 1 ≤ x) :
    x ≤ (Nat.ceil x : ℝ) ∧ (Nat.ceil x : ℝ) < 2*x := by
  have h₁ : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  have h₂ : (Nat.ceil x : ℝ) < x+1 := by
    apply Nat.ceil_lt_add_one
    linarith
  exact ⟨h₁, by linarith⟩

/-- The Qth root of the sum of Qth powers of uniformly bounded coefficients. -/
theorem level_norm_lower (L : ℕ) (Q K : ℝ) (a : Fin L → ℝ)
    (hQ : 0 < Q) (hK : 0 ≤ K) (ha : ∀ i, K ≤ a i) :
    (L : ℝ)^(1/Q) * K ≤ (∑ i, (a i)^Q)^(1/Q) := by
  have h := level_power_sum_lower L Q K a hQ.le hK ha
  have hbase : 0 ≤ (L : ℝ) * K^Q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hK _)
  have hr := Real.rpow_le_rpow hbase h (by positivity : 0 ≤ 1/Q)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hK _),
    ← Real.rpow_mul hK] at hr
  have he : Q * (1/Q) = 1 := by field_simp [ne_of_gt hQ]
  rw [he, Real.rpow_one] at hr
  exact hr

/-- Exact column power of a block matrix with signs in the unique active
block at each level and zero entries in all other blocks.
The block owner can be any function; dyadic ownership is a separate matter. -/
theorem signed_block_column_power (L : ℕ) (g S : Fin L → ℕ)
    (owner : (l : Fin L) → Fin (g l))
    (c : Fin L → ℝ)
    (ε : (l : Fin L) → Fin (g l) → Fin (S l) → ℝ)
    (Q : ℝ) (hQ : 0 < Q) (hc : ∀ l, 0 ≤ c l)
    (hε : ∀ l j k, |ε l j k| = 1) :
    (∑ l, ∑ j : Fin (g l), ∑ k : Fin (S l),
      |if j = owner l then c l * ε l j k else 0|^Q) =
      ∑ l, (S l : ℝ) * (c l)^Q := by
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_eq_single (owner l)]
  · simp [abs_mul, abs_of_nonneg (hc l), hε]
  · intro j _ hj
    simp [hj, Real.zero_rpow (ne_of_gt hQ)]
  · simp

/-- Cancellation of N^d and N^(-d), giving the lower bound in
(coefficient-lower) once the per-level scale estimate is established.
The argument applies to the actual block coefficient sequence. -/
theorem coefficient_lower_from_scales
    (L : ℕ) (N Q d σ : ℝ) (a : Fin L → ℝ)
    (hN : 0 < N) (hQ : 0 < Q)
    (ha : ∀ l, (2 : ℝ)^(-d/(2*σ)) * N^(-d) ≤ a l) :
    (2 : ℝ)^(-d/(2*σ)) * (L : ℝ)^(1/Q) ≤
      N^d * (∑ l, (a l)^Q)^(1/Q) := by
  have hk : 0 ≤ (2 : ℝ)^(-d/(2*σ)) * N^(-d) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hN.le _)
  have hh := level_norm_lower L Q _ a hQ hk ha
  have hn : 0 ≤ N^d := Real.rpow_nonneg hN.le _
  have hc : N^d * N^(-d) = 1 := by
    rw [← Real.rpow_add hN]
    simp
  calc
    _ = ((2 : ℝ)^(-d/(2*σ)) * (L : ℝ)^(1/Q)) * (N^d*N^(-d)) := by
      rw [hc, mul_one]
    _ = N^d * ((L : ℝ)^(1/Q) * ((2 : ℝ)^(-d/(2*σ)) * N^(-d))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hn

#print axioms dyadic_block_size
#print axioms ceiling_scale_bounds
#print axioms level_norm_lower
#print axioms signed_block_column_power
#print axioms coefficient_lower_from_scales

end Bennett

/-! Integration of the concrete dyadic parameters and the outer mixed norm. -/
namespace Bennett
open scoped BigOperators

/-- Zero-based version of the unique consecutive dyadic block containing i. -/
def dyadicOwner (L : ℕ) (l : Fin L) (i : Fin (2^(2*L))) : Fin (2^l.val) :=
  ⟨i.val / 2^(2*L-l.val), by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : ℕ)^(2*L-l.val))).2
    rw [dyadic_block_size L l]
    exact i.isLt⟩

/-- The concrete dyadic scales of the manuscript satisfy the lower estimate
with the same N for every level. -/
theorem concrete_dyadic_scale_lower (L : ℕ) (l : Fin L) (d σ : ℝ)
    (hd : 0 ≤ d) (hσ : 0 < σ) :
    (2 : ℝ)^(-d/(2*σ)) * ((2^(2*L) : ℕ) : ℝ)^(-d) ≤
      ((2^l.val : ℕ) : ℝ)^(-d) *
        (Nat.ceil (((2^(2*L-l.val) : ℕ) : ℝ)^(2*σ)) : ℝ)^(-d/(2*σ)) := by
  let g : ℝ := ((2^l.val : ℕ) : ℝ)
  let P : ℝ := ((2^(2*L-l.val) : ℕ) : ℝ)
  have hg : 0 < g := by dsimp [g]; positivity
  have hP₁ : 1 ≤ P := by
    dsimp [P]
    exact_mod_cast (Nat.succ_le_of_lt (show 0 < (2 : ℕ)^(2*L-l.val) by positivity))
  have hP : 0 < P := lt_of_lt_of_le zero_lt_one hP₁
  have hx : 1 ≤ P^(2*σ) := Real.one_le_rpow hP₁ (by positivity)
  have hceil := ceiling_scale_bounds (P^(2*σ)) hx
  have hprod : g*P = ((2^(2*L) : ℕ) : ℝ) := by
    dsimp [g, P]
    exact_mod_cast dyadic_block_size L l
  have h := (block_scale_bounds g P (Nat.ceil (P^(2*σ)) : ℝ) d σ
    hg hP hd hσ hceil.1 hceil.2.le).1
  rw [hprod] at h
  exact h

/-- Outer R-norm of N columns with a common nonnegative column norm. -/
theorem constant_outer_norm (N : ℕ) (R t : ℝ)
    (hR : 0 < R) (ht : 0 ≤ t) :
    (∑ _i : Fin N, t^R)^(1/R) = (N : ℝ)^(1/R) * t := by
  have hsum : (∑ _i : Fin N, t^R) = (N : ℝ)*t^R := by simp
  rw [hsum, Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg ht _),
    ← Real.rpow_mul ht]
  have he : R*(1/R) = 1 := by field_simp [ne_of_gt hR]
  rw [he, Real.rpow_one]

#print axioms dyadicOwner
#print axioms concrete_dyadic_scale_lower
#print axioms constant_outer_norm

end Bennett


/-! Complete deterministic mixed coefficient lower bound, eq:coefficient-lower. -/
namespace Bennett
open scoped BigOperators

/-- Number of rows per block in the manuscript. -/
noncomputable def dyadicRows (L : ℕ) (σ : ℝ) (l : Fin L) : ℕ :=
  Nat.ceil (((2^(2*L-l.val) : ℕ) : ℝ)^(2*σ))

/-- Amplitude c_l from (block-scales). -/
noncomputable def dyadicWeight (L : ℕ) (s d σ : ℝ) (l : Fin L) : ℝ :=
  ((2^l.val : ℕ) : ℝ)^(-d) * (dyadicRows L σ l : ℝ)^(-1/s)

/-- The equality and lower bound in (coefficient-lower), for every
assignment of real signs. Rows are indexed by the level, the block,
and a row within that block, so no choice of enumeration is needed.
This is only the coefficient estimate, not the operator-norm bound. -/
theorem dyadic_mixed_coefficient_lower
    (L : ℕ) (s Q R d σ : ℝ)
    (hQ : 0 < Q) (hR : 0 < R) (hd : 0 ≤ d) (hσ : 0 < σ)
    (hRrel : 1/R = d) (hQrel : -1/s + 1/Q = -d/(2*σ))
    (ε : (i : Fin (2^(2*L))) → (l : Fin L) →
      Fin (2^l.val) → Fin (dyadicRows L σ l) → ℝ)
    (hε : ∀ i l j k, |ε i l j k| = 1) :
    (2 : ℝ)^(-d/(2*σ)) * (L : ℝ)^(1/Q) ≤
      (∑ i : Fin (2^(2*L)),
        ((∑ l : Fin L, ∑ j : Fin (2^l.val), ∑ k : Fin (dyadicRows L σ l),
          |if j = dyadicOwner L l i then dyadicWeight L s d σ l * ε i l j k else 0|^Q)^(1/Q))^R)^(1/R) := by
  let N : ℕ := 2^(2*L)
  let S : Fin L → ℕ := dyadicRows L σ
  let c : Fin L → ℝ := dyadicWeight L s d σ
  let a : Fin L → ℝ := fun l => c l * (S l : ℝ)^(1/Q)
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hc : ∀ l, 0 ≤ c l := by
    intro l
    unfold c dyadicWeight
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hS : ∀ l, 0 < (S l : ℝ) := by
    intro l
    unfold S dyadicRows
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (Nat.le_ceil _)
  have hlevel : ∀ l, (S l : ℝ) * (c l)^Q = (a l)^Q := by
    intro l
    unfold a
    rw [Real.mul_rpow (hc l) (Real.rpow_nonneg (hS l).le _),
      ← Real.rpow_mul (hS l).le]
    have he : (1/Q)*Q = 1 := by field_simp [ne_of_gt hQ]
    rw [he, Real.rpow_one]
    ring
  have ha : ∀ l, (2 : ℝ)^(-d/(2*σ)) * (N : ℝ)^(-d) ≤ a l := by
    intro l
    unfold a c dyadicWeight
    rw [mul_assoc, ← Real.rpow_add (hS l), hQrel]
    exact concrete_dyadic_scale_lower L l d σ hd hσ
  have hcol : ∀ i : Fin N,
      (∑ l : Fin L, ∑ j : Fin (2^l.val), ∑ k : Fin (S l),
        |if j = dyadicOwner L l i then c l * ε i l j k else 0|^Q) =
        ∑ l, (a l)^Q := by
    intro i
    rw [signed_block_column_power L (fun l => 2^l.val) S
      (fun l => dyadicOwner L l i) c (ε i) Q hQ hc (hε i)]
    exact Finset.sum_congr rfl (fun l _ => hlevel l)
  let t : ℝ := (∑ l, (a l)^Q)^(1/Q)
  have ht : 0 ≤ t := by
    unfold t
    exact Real.rpow_nonneg (Finset.sum_nonneg fun l _ =>
      Real.rpow_nonneg (mul_nonneg (hc l) (Real.rpow_nonneg (hS l).le _)) _) _
  change _ ≤ (∑ i : Fin N, ((∑ l : Fin L, ∑ j : Fin (2^l.val),
    ∑ k : Fin (S l), |if j = dyadicOwner L l i then c l * ε i l j k else 0|^Q)^(1/Q))^R)^(1/R)
  have hsum : (∑ i : Fin N, ((∑ l : Fin L, ∑ j : Fin (2^l.val),
    ∑ k : Fin (S l), |if j = dyadicOwner L l i then c l * ε i l j k else 0|^Q)^(1/Q))^R)
      = ∑ _i : Fin N, t^R := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hcol i]
  rw [hsum, constant_outer_norm N R t hR ht, hRrel]
  exact coefficient_lower_from_scales L (N : ℝ) Q d σ a hN hQ ha

#print axioms dyadic_mixed_coefficient_lower

end Bennett

/-! Covariance contraction for the Gaussian increment computation.
These finite algebraic identities do not assert existence or independence
of Gaussian random variables; the covariance hypotheses must be supplied
by the probability theory of the actual processes. -/
namespace Bennett
open scoped BigOperators

/-- Contract a finite covariance kernel which is the identity matrix. -/
theorem diagonal_covariance_contraction {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ℝ) (K : ι → ι → ℝ)
    (hK : ∀ i j, K i j = if i = j then 1 else 0) :
    (∑ i, ∑ j, a i * a j * K i j) = ∑ i, (a i)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [hK]
    simp
    ring
  · intro j _ hj
    rw [hK, if_neg (Ne.symm hj), mul_zero]
  · simp

/-- A two-family covariance kernel has zero cross-contribution when the
families are uncorrelated. This accounts for the cross term in U+V. -/
theorem zero_cross_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (K : ι → κ → ℝ)
    (hK : ∀ i j, K i j = 0) :
    (∑ i, ∑ j, a i * b j * K i j) = 0 := by
  simp [hK]

#print axioms diagonal_covariance_contraction
#print axioms zero_cross_covariance

end Bennett


/-! Exponent arithmetic and unboundedness at the end of Proposition corner
and its specialization to Theorem A. No probabilistic norm bound is
asserted here. -/
namespace Bennett

/-- The loss of the operator-norm bound is strictly smaller than the
coefficient exponent; this is the exact positive gap in Proposition corner. -/
theorem corner_exponent_gap (b d σ Q : ℝ)
    (hb : 0 < b) (hσ : 0 < σ)
    (hd : d = σ - b) (hQ : 1/Q = 1-b-d/(2*σ)) :
    1/Q - (1/2-b) = b/(2*σ) ∧ 0 < b/(2*σ) := by
  constructor
  · rw [hQ, hd]
    have hden : 2*σ ≠ 0 := by positivity
    field_simp [hden]
    ring
  · exact div_pos hb (by positivity)

/-- Specialization of the corner exponent to the critical Bennett endpoint. -/
theorem bennett_growth_exponent {p q : ℝ}
    (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    s0 p q * (1-1/p)/2 = 1/2+1/q-1/p ∧ 0 < 1/2+1/q-1/p := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpm : 0 < p-1 := by linarith
  have he : s0 p q * (1-1/p)/2 = 1/2+1/q-1/p := by
    unfold s0 numerator
    field_simp [ne_of_gt hp0, ne_of_gt hq0, ne_of_gt hpm]
    ring
  refine ⟨he, ?_⟩
  rw [← he]
  have hs : 0 < s0 p q := lt_trans (by norm_num) (s0_gt_two hp hpq hq)
  have hb : 0 < 1-1/p := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hp0).2 (by simpa using hp)
  exact div_pos (mul_pos hs hb) (by norm_num)

/-- The final deterministic contradiction: a positive power of the level
parameter cannot obey a uniform upper bound. -/
theorem no_uniform_positive_power (c a C : ℝ)
    (hc : 0 < c) (ha : 0 < a) :
    ¬ (∀ L : ℕ, c * (L : ℝ)^a ≤ C) := by
  intro h
  let t : ℝ := max 1 (C/c+1)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨L, hL⟩ := exists_nat_gt (t^(1/a))
  have hpow : (t^(1/a))^a < (L : ℝ)^a :=
    Real.rpow_lt_rpow (Real.rpow_nonneg ht.le _) hL ha
  rw [← Real.rpow_mul ht.le] at hpow
  have he : (1/a)*a = 1 := by field_simp [ne_of_gt ha]
  rw [he, Real.rpow_one] at hpow
  have hCt : C/c < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hC : C < c * (L : ℝ)^a := by
    have h' := (div_lt_iff₀ hc).1 (lt_trans hCt hpow)
    simpa [mul_comm] using h'
  exact (not_lt_of_ge (h L)) hC

#print axioms corner_exponent_gap
#print axioms bennett_growth_exponent
#print axioms no_uniform_positive_power

end Bennett


/-! Integral identities for finite linear random processes.
Mathlib v4.19.0: integral_finset_sum, integrable_finset_sum,
Integrable.const_mul and integral_const_mul. Pairwise product integrability
and the moment hypotheses are explicit; Gaussian product laws are not
yet established by these declarations. -/
namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- Expand the expectation of a product of finite linear combinations
into the finite matrix of pairwise second moments. -/
theorem integral_linear_product {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] (μ : Measure Ω)
    (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ)
    (a : ι → ℝ) (b : κ → ℝ)
    (hint : ∀ i j, Integrable (fun ω => X i ω * Y j ω) μ) :
    (∫ ω, (∑ i, a i * X i ω) * (∑ j, b j * Y j ω) ∂μ) =
      ∑ i, ∑ j, a i * b j * (∫ ω, X i ω * Y j ω ∂μ) := by
  have hi : ∀ i j, Integrable (fun ω => (a i * b j) * (X i ω * Y j ω)) μ :=
    fun i j => (hint i j).const_mul (a i * b j)
  have ho : ∀ i, Integrable (fun ω => ∑ j, (a i * b j) * (X i ω * Y j ω)) μ :=
    fun i => integrable_finset_sum Finset.univ (fun j _ => hi i j)
  calc
    _ = ∫ ω, ∑ i, ∑ j, (a i * b j) * (X i ω * Y j ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∫ ω, ∑ j, (a i * b j) * (X i ω * Y j ω) ∂μ :=
      integral_finset_sum Finset.univ (fun i _ => ho i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum Finset.univ (fun j _ => hi i j)]
      apply Finset.sum_congr rfl
      intro j _
      exact integral_const_mul (a i * b j) (fun ω => X i ω * Y j ω)

/-- Actual integrated square of a linear random process under identity
second moments. This applies to centered independent standard Gaussians
once their moment and integrability hypotheses have been proved. -/
theorem integral_linear_square {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (X : ι → Ω → ℝ) (a : ι → ℝ)
    (hint : ∀ i j, Integrable (fun ω => X i ω * X j ω) μ)
    (hK : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = if i = j then 1 else 0) :
    (∫ ω, (∑ i, a i * X i ω)^2 ∂μ) = ∑ i, (a i)^2 := by
  calc
    _ = ∫ ω, (∑ i, a i * X i ω) * (∑ j, a j * X j ω) ∂μ := by
      simp only [pow_two]
    _ = ∑ i, ∑ j, a i * a j * (∫ ω, X i ω * X j ω ∂μ) :=
      integral_linear_product μ X X a a hint
    _ = _ := diagonal_covariance_contraction a
      (fun i j => ∫ ω, X i ω * X j ω ∂μ) hK

/-- Integrated squared increments, in the form required for the
comparison of the processes in (gaussian-process). -/
theorem integral_linear_increment_square {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (X : ι → Ω → ℝ) (a a' : ι → ℝ)
    (hint : ∀ i j, Integrable (fun ω => X i ω * X j ω) μ)
    (hK : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = if i = j then 1 else 0) :
    (∫ ω, ((∑ i, a i * X i ω) - (∑ i, a' i * X i ω))^2 ∂μ) =
      ∑ i, (a i - a' i)^2 := by
  calc
    _ = ∫ ω, (∑ i, (a i - a' i) * X i ω)^2 ∂μ := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ = _ := integral_linear_square μ X (fun i => a i - a' i) hint hK

/-- Integrated cross moment between two finite families with zero
pairwise cross moments. This supplies the cross term of U and V. -/
theorem integral_linear_cross_zero {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] (μ : Measure Ω)
    (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ)
    (a : ι → ℝ) (b : κ → ℝ)
    (hint : ∀ i j, Integrable (fun ω => X i ω * Y j ω) μ)
    (hK : ∀ i j, (∫ ω, X i ω * Y j ω ∂μ) = 0) :
    (∫ ω, (∑ i, a i * X i ω) * (∑ j, b j * Y j ω) ∂μ) = 0 := by
  rw [integral_linear_product μ X Y a b hint]
  exact zero_cross_covariance a b (fun i j => ∫ ω, X i ω * Y j ω ∂μ) hK

#print axioms integral_linear_product
#print axioms integral_linear_square
#print axioms integral_linear_increment_square
#print axioms integral_linear_cross_zero

end Bennett


/-! Integrated increment domination for the three processes of
(gaussian-process). The random coordinate families are indexed by
dependent sums and disjoint unions, with orthonormal second moments.
The Gaussian law itself and the comparison theorem remain separate. -/
namespace Bennett
open scoped BigOperators
open MeasureTheory

def OrthonormalMoments {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  (∀ i j, Integrable (fun ω => X i ω * X j ω) μ) ∧
  (∀ i, (∫ ω, X i ω * X i ω ∂μ) = 1) ∧
  (∀ i j, i ≠ j → (∫ ω, X i ω * X j ω ∂μ) = 0)

theorem orthonormal_increment_square {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) (X : ι → Ω → ℝ)
    (a a' : ι → ℝ) (h : OrthonormalMoments μ X) :
    (∫ ω, ((∑ i, a i * X i ω) - (∑ i, a' i * X i ω))^2 ∂μ) =
      ∑ i, (a i - a' i)^2 := by
  classical
  apply integral_linear_increment_square μ X a a' h.1
  intro i j
  by_cases hij : i = j
  · subst j
    simpa using h.2.1 i
  · rw [if_neg hij]
    exact h.2.2 i j hij

/-- Coefficient array of Z, indexed by all prescribed matrix entries. -/
def tensorCoefficients {B : Type*} {I J : B → Type*}
    (c : B → ℝ) (v : (b : B) → I b → ℝ)
    (w : (b : B) → J b → ℝ) : (Σ b, I b × J b) → ℝ :=
  fun k => c k.1 * (v k.1 k.2.1 * w k.1 k.2.2)

/-- Coefficient array of U+V, on the disjoint union of its two
coordinate families. -/
noncomputable def comparisonCoefficients {B : Type*} {I J : B → Type*}
    [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    (c : B → ℝ) (v : (b : B) → I b → ℝ)
    (w : (b : B) → J b → ℝ) :
    ((Σ b, I b) ⊕ (Σ b, J b)) → ℝ :=
  Sum.elim (fun k => c k.1 * (norm2 (w k.1) * v k.1 k.2))
    (fun k => c k.1 * (norm2 (v k.1) * w k.1 k.2))

/-- Squared increment comparison in the precise block form used in
the manuscript, under explicit second-moment hypotheses. -/
theorem integrated_tensor_increment_domination
    {Ω B : Type*} [MeasurableSpace Ω] [Fintype B]
    {I J : B → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    (μ : Measure Ω)
    (G : (Σ b, I b × J b) → Ω → ℝ)
    (H : ((Σ b, I b) ⊕ (Σ b, J b)) → Ω → ℝ)
    (hG : OrthonormalMoments μ G) (hH : OrthonormalMoments μ H)
    (c : B → ℝ) (v v' : (b : B) → I b → ℝ)
    (w w' : (b : B) → J b → ℝ) :
    (∫ ω, ((∑ k, tensorCoefficients c v w k * G k ω) -
      (∑ k, tensorCoefficients c v' w' k * G k ω))^2 ∂μ) ≤
    (∫ ω, ((∑ k, comparisonCoefficients c v w k * H k ω) -
      (∑ k, comparisonCoefficients c v' w' k * H k ω))^2 ∂μ) := by
  rw [orthonormal_increment_square μ G _ _ hG,
    orthonormal_increment_square μ H _ _ hH]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Fintype.sum_sum_type,
    tensorCoefficients, comparisonCoefficients, Sum.elim_inl, Sum.elim_inr,
    ← mul_sub, mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  simpa only [mul_add] using weighted_block_increments c v v' w w'

#print axioms orthonormal_increment_square
#print axioms integrated_tensor_increment_domination

end Bennett

/-! Actual Gaussian integrability via the moment generating function.
A variable whose law is the standard Gaussian has exponential moments
at every real parameter, hence all finite absolute moments. -/
namespace Bennett
open MeasureTheory ProbabilityTheory

theorem gaussian_exp_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ := by
  apply (mgf_pos_iff (X := X) (μ := μ) (t := t)).1
  rw [mgf_gaussianReal hX]
  exact Real.exp_pos _

theorem gaussian_integrable_exp_set {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1) :
    integrableExpSet X μ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  exact gaussian_exp_integrable μ X hX t

theorem gaussian_power_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1) (n : ℕ) :
    Integrable (fun ω => (X ω)^n) μ := by
  apply integrable_pow_of_mem_interior_integrableExpSet (X := X) (μ := μ) ?_ n
  rw [gaussian_integrable_exp_set μ X hX, interior_univ]
  exact Set.mem_univ _

theorem gaussian_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1) (p : NNReal) :
    MemLp X p μ := by
  apply memLp_of_mem_interior_integrableExpSet (X := X) (μ := μ) ?_ p
  rw [gaussian_integrable_exp_set μ X hX, interior_univ]
  exact Set.mem_univ _

/-- Pairwise integrability for independent Gaussian coordinates; the
product integrability follows from square integrability, even without
independence. -/
theorem gaussian_pair_product_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1)
    (hY : Measure.map Y μ = gaussianReal 0 1) :
    Integrable (fun ω => X ω * Y ω) μ := by
  have hx : MemLp X 2 μ := by
    simpa using gaussian_memLp μ X hX 2
  have hy : MemLp Y 2 μ := by
    simpa using gaussian_memLp μ Y hY 2
  have hxy : MemLp (fun ω => X ω * Y ω) 1 μ := hy.mul' hx
  exact (memLp_one_iff_integrable).1 hxy

#print axioms gaussian_exp_integrable
#print axioms gaussian_integrable_exp_set
#print axioms gaussian_power_integrable
#print axioms gaussian_memLp
#print axioms gaussian_pair_product_integrable

end Bennett


/-! Standard Gaussian first and second moments via its complex MGF.
The law of each coordinate and independence are explicit hypotheses;
the product probability space will be constructed separately. -/
namespace Bennett
open MeasureTheory ProbabilityTheory

theorem gaussian_complex_mgf_formula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1) :
    complexMGF X μ = fun z : ℂ => Complex.exp (z^2/2) := by
  funext z
  simpa using complexMGF_gaussianReal hX z

theorem gaussian_complex_mgf_deriv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1) :
    deriv (complexMGF X μ) = fun z : ℂ => z * Complex.exp (z^2/2) := by
  rw [gaussian_complex_mgf_formula μ X hX]
  funext z
  have hinner : HasDerivAt (fun w : ℂ => w^2/2) z z := by
    have hh : HasDerivAt (fun w : ℂ => w^2) (2*z) z := by
      simpa [id] using (hasDerivAt_id z).pow 2
    convert hh.div_const 2 using 1
    ring
  have h := hinner.cexp
  simpa [mul_comm] using h.deriv

theorem gaussian_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1) :
    (∫ ω, X ω ∂μ) = 0 := by
  have hz : (0 : ℂ).re ∈ interior (integrableExpSet X μ) := by
    rw [gaussian_integrable_exp_set μ X hX, interior_univ]
    exact Set.mem_univ _
  have h := (hasDerivAt_complexMGF (X := X) (μ := μ) hz).deriv
  rw [gaussian_complex_mgf_deriv μ X hX] at h
  have he : (∫ ω, (X ω : ℂ) ∂μ) = 0 := by
    simpa using h.symm
  rw [integral_complex_ofReal] at he
  exact_mod_cast he

theorem gaussian_second_moment_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1) :
    (∫ ω, (X ω)^2 ∂μ) = 1 := by
  have hz : (0 : ℂ).re ∈ interior (integrableExpSet X μ) := by
    rw [gaussian_integrable_exp_set μ X hX, interior_univ]
    exact Set.mem_univ _
  have hinner : HasDerivAt (fun w : ℂ => w^2/2) 0 0 := by
    convert ((hasDerivAt_id (0 : ℂ)).pow 2).div_const 2 using 1
    norm_num
  have hd : HasDerivAt (fun z : ℂ => z * Complex.exp (z^2/2)) 1 0 := by
    convert (hasDerivAt_id (0 : ℂ)).mul hinner.cexp using 1
    simp
  have h := iteratedDeriv_complexMGF (X := X) (μ := μ) hz 2
  have hd₂ : iteratedDeriv 2 (complexMGF X μ) 0 = 1 := by
    rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
      gaussian_complex_mgf_deriv μ X hX]
    exact hd.deriv
  rw [hd₂] at h
  have he : (∫ ω, ((X ω)^2 : ℝ) ∂μ) = 1 := by
    have hc : (∫ ω, (((X ω)^2 : ℝ) : ℂ) ∂μ) = 1 := by
      simpa using h.symm
    rw [integral_complex_ofReal] at hc
    exact_mod_cast hc
  exact he

/-- Independent standard Gaussian variables have zero mixed second
moment. Independence is used here, not merely uncorrelatedness. -/
theorem gaussian_independent_cross_moment_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    (hX : Measure.map X μ = gaussianReal 0 1)
    (hY : Measure.map Y μ = gaussianReal 0 1)
    (hind : IndepFun X Y μ) :
    (∫ ω, X ω * Y ω ∂μ) = 0 := by
  have hx : Integrable X μ := by
    simpa using gaussian_power_integrable μ X hX 1
  have hy : Integrable Y μ := by
    simpa using gaussian_power_integrable μ Y hY 1
  change integral μ (X * Y) = 0
  rw [hind.integral_mul_of_integrable hx hy,
    gaussian_mean_zero μ X hX, gaussian_mean_zero μ Y hY, mul_zero]

/-- The precise moment hypotheses needed by the integrated increment
comparison follow from independent standard Gaussian coordinate laws. -/
theorem independent_gaussians_orthonormal_moments
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measure.map (X i) μ = gaussianReal 0 1)
    (hind : iIndepFun X μ) : OrthonormalMoments μ X := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact gaussian_pair_product_integrable μ (X i) (X j) (hX i) (hX j)
  · intro i
    simpa only [pow_two] using gaussian_second_moment_one μ (X i) (hX i)
  · intro i j hij
    exact gaussian_independent_cross_moment_zero μ (X i) (X j)
      (hX i) (hX j) (hind.indepFun hij)

#print axioms gaussian_complex_mgf_formula
#print axioms gaussian_complex_mgf_deriv
#print axioms gaussian_mean_zero
#print axioms gaussian_second_moment_one
#print axioms gaussian_independent_cross_moment_zero
#print axioms independent_gaussians_orthonormal_moments

end Bennett


/-! The finite product Gaussian probability space used in the manuscript.
Coordinate maps have standard Gaussian marginals and are mutually independent.
The index type can be a disjoint union of the three coordinate families. -/
namespace Bennett
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def gaussianProduct (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

instance gaussianProduct_probability (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussianProduct ι) := by
  unfold gaussianProduct
  infer_instance

/-- Each coordinate projection has exactly the standard Gaussian law. -/
theorem gaussian_product_coordinate_law {ι : Type*} [Fintype ι] (i : ι) :
    Measure.map (fun ω : ι → ℝ => ω i) (gaussianProduct ι) =
      gaussianReal 0 1 := by
  classical
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  let t : ι → Set ℝ := fun j => if j = i then s else Set.univ
  have hpre : (fun ω : ι → ℝ => ω i) ⁻¹' s = Set.univ.pi t := by
    ext ω
    constructor
    · intro h
      apply Set.mem_pi.mpr
      intro j _
      by_cases hj : j = i
      · subst j
        simpa [t] using h
      · simp [t, hj]
    · intro h
      have hh := Set.mem_pi.mp h i (Set.mem_univ i)
      simpa [t] using hh
  rw [hpre, gaussianProduct, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp [t]
  · intro j _ hj
    simp [t, hj]
  · simp

/-- The coordinate random variables on the product space are independent. -/
theorem gaussian_product_independent {ι : Type*} [Fintype ι] :
    iIndepFun (fun (i : ι) (ω : ι → ℝ) => ω i) (gaussianProduct ι) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply i).aemeasurable)).2
  simp only [gaussian_product_coordinate_law]
  change Measure.map id (gaussianProduct ι) = gaussianProduct ι
  rw [Measure.map_id]

/-- Every injectively selected subfamily of the product coordinates
satisfies the orthonormal moment hypotheses. This allows the tensor and
comparison processes to be defined on one and the same space. -/
theorem gaussian_product_subfamily_moments {ι κ : Type*} [Fintype ι]
    (e : κ → ι) (he : Function.Injective e) :
    OrthonormalMoments (gaussianProduct ι) (fun k ω => ω (e k)) := by
  apply independent_gaussians_orthonormal_moments
  · intro k
    exact gaussian_product_coordinate_law (e k)
  · exact (gaussian_product_independent (ι := ι)).precomp he

#print axioms gaussianProduct_probability
#print axioms gaussian_product_coordinate_law
#print axioms gaussian_product_independent
#print axioms gaussian_product_subfamily_moments

end Bennett

/-! Specialization to the actual finite product Gaussian probability space.
The increment comparison now has no additional moment assumptions.
The comparison of expected suprema (Sudakov--Fernique) is separate. -/
namespace Bennett
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- All coordinates of the tensor and comparison processes, indexed
as a single disjoint union on the same Gaussian product space. -/
abbrev GaussianBlockIndex {B : Type*} (I J : B → Type*) :=
  (Σ b, I b × J b) ⊕ ((Σ b, I b) ⊕ (Σ b, J b))

/-- The increment hypothesis of Sudakov--Fernique for the concrete
Gaussian block processes, with no extra moment assumptions. -/
theorem gaussian_block_increment_domination
    {B : Type*} [Fintype B] {I J : B → Type*}
    [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    (c : B → ℝ) (v v' : (b : B) → I b → ℝ)
    (w w' : (b : B) → J b → ℝ) :
    (∫ ω : GaussianBlockIndex I J → ℝ,
      ((∑ k, tensorCoefficients c v w k * ω (Sum.inl k)) -
       (∑ k, tensorCoefficients c v' w' k * ω (Sum.inl k)))^2
      ∂(gaussianProduct (GaussianBlockIndex I J))) ≤
    (∫ ω : GaussianBlockIndex I J → ℝ,
      ((∑ k, comparisonCoefficients c v w k * ω (Sum.inr k)) -
       (∑ k, comparisonCoefficients c v' w' k * ω (Sum.inr k)))^2
      ∂(gaussianProduct (GaussianBlockIndex I J))) := by
  exact integrated_tensor_increment_domination
    (gaussianProduct (GaussianBlockIndex I J))
    (fun k ω => ω (Sum.inl k)) (fun k ω => ω (Sum.inr k))
    (gaussian_product_subfamily_moments Sum.inl Sum.inl_injective)
    (gaussian_product_subfamily_moments Sum.inr Sum.inr_injective)
    c v v' w w'

#print axioms gaussian_block_increment_domination

end Bennett


/-! Finite Gaussian comparison: the algebraic part of the soft maximum
interpolation argument. The analytic Gaussian integration-by-parts
identity and differentiation under the integral remain to be proved. -/
namespace Bennett
open scoped BigOperators

/-- Softmax weights for the log-sum-exp approximation. -/
noncomputable def softmaxWeight {ι : Type*} [Fintype ι]
    (β : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (β * x i) / (∑ j, Real.exp (β * x j))

theorem softmax_weight_nonneg {ι : Type*} [Fintype ι]
    (β : ℝ) (x : ι → ℝ) (i : ι) :
    0 ≤ softmaxWeight β x i := by
  unfold softmaxWeight
  exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun j _ => Real.exp_nonneg _)

theorem softmax_weight_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (x : ι → ℝ) :
    (∑ i, softmaxWeight β x i) = 1 := by
  have hp : 0 < ∑ j, Real.exp (β * x j) := by
    exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [softmaxWeight, ← Finset.sum_div]
  exact div_self (ne_of_gt hp)

/-- Covariance contraction of the softmax Hessian, expressed as a
weighted average of differences of squared increment metrics.
The identity only needs the weights to sum to one. -/
theorem covariance_increment_contraction {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (D : ι → ι → ℝ) (hp : (∑ i, p i) = 1) :
    (∑ i, ∑ j, p i * p j * (D i i + D j j - 2 * D i j)) =
      2 * ((∑ i, p i * D i i) - ∑ i, ∑ j, p i * p j * D i j) := by
  have h₁ : (∑ i, ∑ j, p i * p j * D i i) = ∑ i, p i * D i i := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j, (p i * D i i) * p j := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (p i * D i i) * (∑ j, p j) := by rw [Finset.mul_sum]
      _ = _ := by rw [hp, mul_one]
  have h₂ : (∑ i, ∑ j, p i * p j * D j j) = ∑ j, p j * D j j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ∑ i, (p j * D j j) * p i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (p j * D j j) * (∑ i, p i) := by rw [Finset.mul_sum]
      _ = _ := by rw [hp, mul_one]
  have h₃ : (∑ i, ∑ j, p i * p j * (D i i + D j j - 2 * D i j)) =
      (∑ i, ∑ j, p i * p j * D i i) +
      (∑ i, ∑ j, p i * p j * D j j) -
      2 * (∑ i, ∑ j, p i * p j * D i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h₃, h₁, h₂]
  ring

/-- Pointwise increment domination gives the sign of the interpolation
covariance contraction, for every softmax probability vector. -/
theorem softmax_covariance_contraction_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (x : ι → ℝ) (D : ι → ι → ℝ)
    (hD : ∀ i j, 0 ≤ D i i + D j j - 2 * D i j) :
    0 ≤ (∑ i, softmaxWeight β x i * D i i) -
      ∑ i, ∑ j, softmaxWeight β x i * softmaxWeight β x j * D i j := by
  have h : 0 ≤ ∑ i, ∑ j, softmaxWeight β x i * softmaxWeight β x j *
      (D i i + D j j - 2 * D i j) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (softmax_weight_nonneg β x i)
      (softmax_weight_nonneg β x j)) (hD i j)
  rw [covariance_increment_contraction _ D (softmax_weight_sum β x)] at h
  linarith

#print axioms softmax_weight_nonneg
#print axioms softmax_weight_sum
#print axioms covariance_increment_contraction
#print axioms softmax_covariance_contraction_nonneg

end Bennett


namespace Bennett
open scoped BigOperators

noncomputable def smoothMaximum {ι : Type*} [Fintype ι]
    (β : ℝ) (x : ι → ℝ) : ℝ :=
  Real.log (∑ i, Real.exp (β * x i)) / β

/-- Uniform approximation of the finite maximum, with explicit error.
The value m is attained at k. -/
theorem smooth_maximum_bounds {ι : Type*} [Fintype ι]
    (β : ℝ) (hβ : 0 < β) (x : ι → ℝ) (k : ι)
    (hm : ∀ i, x i ≤ x k) :
    x k ≤ smoothMaximum β x ∧
      smoothMaximum β x ≤ x k + Real.log (Fintype.card ι : ℝ) / β := by
  classical
  let S := ∑ i, Real.exp (β * x i)
  have hlo : Real.exp (β * x k) ≤ S := by
    exact Finset.single_le_sum (fun i _ => Real.exp_nonneg (β * x i)) (Finset.mem_univ k)
  have hS : 0 < S := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hhi : S ≤ (Fintype.card ι : ℝ) * Real.exp (β * x k) := by
    calc
      S ≤ ∑ _i : ι, Real.exp (β * x k) := by
        apply Finset.sum_le_sum
        intro i _
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm i) hβ.le)
      _ = _ := by simp [mul_comm]
  have hc : 0 < (Fintype.card ι : ℝ) := by
    letI : Nonempty ι := ⟨k⟩
    exact_mod_cast Fintype.card_pos
  have hloglo := Real.log_le_log (Real.exp_pos (β * x k)) hlo
  rw [Real.log_exp] at hloglo
  have hloghi := Real.log_le_log hS hhi
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hloghi
  unfold smoothMaximum
  change x k ≤ Real.log S / β ∧ Real.log S / β ≤ _
  constructor
  · exact (le_div_iff₀ hβ).2 (by linarith)
  · apply (div_le_iff₀ hβ).2
    calc
      Real.log S ≤ Real.log (Fintype.card ι : ℝ) + β * x k := hloghi
      _ = (x k + Real.log (Fintype.card ι : ℝ) / β) * β := by
        field_simp
        ring

/-- Remove the smoothing error without a limiting interchange.
This applies once the integrated smooth comparison is established. -/
theorem remove_smooth_maximum_error (a b C : ℝ) (hC : 0 ≤ C)
    (h : ∀ β : ℝ, 0 < β → a ≤ b + C / β) : a ≤ b := by
  by_contra! hab
  let β := (C + 1) / (a - b)
  have hβ : 0 < β := div_pos (by linarith) (sub_pos.mpr hab)
  have hh := h β hβ
  have hh' : (a - b) * β ≤ C := by
    apply (le_div_iff₀ hβ).mp
    linarith
  have he : (a - b) * β = C + 1 := by
    dsimp [β]
    field_simp [sub_ne_zero.mpr (ne_of_gt hab)]
  linarith

#print axioms smooth_maximum_bounds
#print axioms remove_smooth_maximum_error
end Bennett


namespace Bennett

/-- The exact level multiplier in the proof of (U-bound) is at most one.
The ceiling inequality is the one furnished by the dyadic construction. -/
theorem u_level_multiplier_le_one (P S g σ b d : ℝ)
    (hP : 0 < P) (hS : 0 < S) (hg : 0 < g)
    (hd : d = σ - b) (hceil : P ^ (2 * σ) ≤ S) :
    (g ^ (-d) * S ^ (b - 1)) * P ^ σ *
      g ^ (σ - b) * S ^ (1/2 - b) ≤ 1 := by
  have hgcancel : g ^ (-d) * g ^ (σ - b) = 1 := by
    rw [← Real.rpow_add hg, hd]
    rw [show -(σ - b) + (σ - b) = 0 by ring, Real.rpow_zero]
  have hScancel : S ^ (b - 1) * S ^ (1/2 - b) = S ^ (-(1/2 : ℝ)) := by
    rw [← Real.rpow_add hS]
    congr 1
    ring
  have hp : P ^ σ ≤ S ^ (1/2 : ℝ) := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hP.le (2 * σ)) hceil
      (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [← Real.rpow_mul hP.le] at hh
    rw [show 2 * σ * (1/2 : ℝ) = σ by ring] at hh
    exact hh
  calc
    _ = (g ^ (-d) * g ^ (σ - b)) *
        (S ^ (b - 1) * S ^ (1/2 - b)) * P ^ σ := by ring
    _ = S ^ (-(1/2 : ℝ)) * P ^ σ := by rw [hgcancel, hScancel, one_mul]
    _ ≤ S ^ (-(1/2 : ℝ)) * S ^ (1/2 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hS.le _)
    _ = 1 := by
      rw [← Real.rpow_add hS]
      norm_num

#print axioms u_level_multiplier_le_one
end Bennett


/-! Backward proof architecture: the finite-dimensional endpoint obstruction.
The analytic witness is an explicit hypothesis, not an axiom or an
assertion of existence. This separates the end of Theorem A from the
construction of the corner matrices. -/
namespace Bennett
open scoped BigOperators

noncomputable def finiteLp {ι : Type*} [Fintype ι]
    (p : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, |x i|^p)^(1/p)

noncomputable def mixedColumnNorm {I J : Type*} [Fintype I] [Fintype J]
    (r q : ℝ) (A : J → I → ℝ) : ℝ :=
  (∑ i, (finiteLp q (fun j => A j i))^r)^(1/r)

/-- A bound for the weak s-norm of the columns in the finite l_p space,
tested against every vector in the unit l_(p') ball. -/
def MatrixWeakBound {I J : Type*} [Fintype I] [Fintype J]
    (p s : ℝ) (A : J → I → ℝ) (K : ℝ) : Prop :=
  ∀ y : J → ℝ, finiteLp (p/(p-1)) y ≤ 1 →
    finiteLp s (fun i => ∑ j, A j i * y j) ≤ K

/-- The exact finite matrix uniform inequality in (summing), formulated
using upper bounds for the weak norm rather than an explicit supremum.
Equivalence to the infinite-dimensional inclusion is a separate task. -/
def UniformFiniteSumming (p q r s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (I J : Type) [Fintype I] [Fintype J] (A : J → I → ℝ) (K : ℝ),
      0 ≤ K → MatrixWeakBound p s A K → mixedColumnNorm r q A ≤ C*K

/-- Core backward implication: matrices whose coefficient lower power
exceeds the upper power of the weak norm exclude any uniform constant.
No Gaussian estimate, duality, or existence of these matrices is
assumed proved here; all analytic obligations are in hwitness. -/
theorem no_uniform_finite_summing_of_power_witness
    (p q r s a b c D : ℝ) (hc : 0 < c) (hD : 0 < D) (hgap : a < b)
    (hwitness : ∀ L : ℕ, 0 < L →
      ∃ (N M : ℕ) (A : Fin M → Fin N → ℝ),
        c * (L : ℝ)^b ≤ mixedColumnNorm r q A ∧
        MatrixWeakBound p s A (D * (L : ℝ)^a)) :
    ¬ UniformFiniteSumming p q r s := by
  rintro ⟨C, hC, hbound⟩
  apply no_uniform_positive_power c (b-a) (C*D) hc (sub_pos.mpr hgap)
  intro L
  by_cases hL : L = 0
  · subst L
    simp [Real.zero_rpow (ne_of_gt (sub_pos.mpr hgap)), mul_nonneg hC.le hD.le]
  · have hLnat : 0 < L := Nat.pos_of_ne_zero hL
    have hLreal : 0 < (L : ℝ) := by exact_mod_cast hLnat
    obtain ⟨N, M, A, hlo, hweak⟩ := hwitness L hLnat
    have hpow : 0 < (L : ℝ)^a := Real.rpow_pos_of_pos hLreal _
    have hhi := hbound (Fin N) (Fin M) A (D * (L : ℝ)^a)
      (mul_nonneg hD.le hpow.le) hweak
    apply (mul_le_mul_right hpow).mp
    calc
      (c * (L : ℝ)^(b-a)) * (L : ℝ)^a = c * (L : ℝ)^b := by
        rw [mul_assoc, ← Real.rpow_add hLreal]
        congr 2
        ring
      _ ≤ mixedColumnNorm r q A := hlo
      _ ≤ C * (D * (L : ℝ)^a) := hhi
      _ = (C*D) * (L : ℝ)^a := by ring

/-- Specialize the backward implication to the critical Bennett exponents.
The exact weak-column witness is still an explicit open dependency.
This is a conditional finite endpoint result, not Theorem A itself. -/
theorem bennett_finite_endpoint_of_power_witness
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    (c D : ℝ) (hc : 0 < c) (hD : 0 < D)
    (hwitness : ∀ L : ℕ, 0 < L →
      ∃ (N M : ℕ) (A : Fin M → Fin N → ℝ),
        c * (L : ℝ)^(1/q) ≤ mixedColumnNorm (r0 p q) q A ∧
        MatrixWeakBound p (s0 p q) A (D * (L : ℝ)^(1/p-1/2))) :
    ¬ UniformFiniteSumming p q (r0 p q) (s0 p q) := by
  apply no_uniform_finite_summing_of_power_witness p q (r0 p q) (s0 p q)
    (1/p-1/2) (1/q) c D hc hD
  · have h := (bennett_growth_exponent hp hpq hq).2
    linarith
  · exact hwitness

#print axioms no_uniform_finite_summing_of_power_witness
#print axioms bennett_finite_endpoint_of_power_witness
end Bennett


/-! Backward proof: isolate the actual signed dyadic weak-norm estimate.
The lower coefficient estimate is reused without an extra hypothesis. -/
namespace Bennett
open scoped BigOperators

abbrev CriticalDyadicRow (L : ℕ) (p q : ℝ) :=
  Σ l : Fin L, Fin (2^l.val) × Fin (dyadicRows L (1/s0 p q) l)

noncomputable def criticalDyadicMatrix (L : ℕ) (p q : ℝ)
    (ε : Fin (2^(2*L)) → (l : Fin L) →
      Fin (2^l.val) → Fin (dyadicRows L (1/s0 p q) l) → ℝ) :
    CriticalDyadicRow L p q → Fin (2^(2*L)) → ℝ :=
  fun j i => if j.2.1 = dyadicOwner L j.1 i then
    dyadicWeight L p (1/r0 p q) (1/s0 p q) j.1 *
      ε i j.1 j.2.1 j.2.2 else 0

/-- Specialization of the certified lower bound to the actual endpoint
matrix, with its row type and mixed norm fixed. -/
theorem critical_dyadic_coefficient_lower
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hq : q < 2) (L : ℕ)
    (ε : Fin (2^(2*L)) → (l : Fin L) →
      Fin (2^l.val) → Fin (dyadicRows L (1/s0 p q) l) → ℝ)
    (hε : ∀ i l j k, |ε i l j k| = 1) :
    (2 : ℝ)^(-(1/r0 p q)/(2*(1/s0 p q))) * (L : ℝ)^(1/q) ≤
      mixedColumnNorm (r0 p q) q (criticalDyadicMatrix L p q ε) := by
  have hs : 0 < s0 p q := by linarith [s0_gt_two hp hpq hq]
  have hr : 0 < r0 p q := by
    linarith [s0_gt_two hp hpq hq, r0_gt_s0 hp hpq hq]
  have hratio : (1/r0 p q)/(2*(1/s0 p q)) = s0 p q/(2*r0 p q) := by
    field_simp [ne_of_gt hs, ne_of_gt hr]
    ring
  have hrel : -1/p + 1/q = -(1/r0 p q)/(2*(1/s0 p q)) := by
    calc
      -1/p + 1/q = -((1/r0 p q)/(2*(1/s0 p q))) := by
        rw [hratio]
        have hh := critical_second hp hpq hq
        calc
          -1/p + 1/q = -(1/p) + 1/q := by ring
          _ = _ := by rw [← hh]; ring
      _ = _ := by ring
  simpa only [mixedColumnNorm, finiteLp, Fintype.sum_sigma, Fintype.sum_prod_type,
    criticalDyadicMatrix] using
    dyadic_mixed_coefficient_lower L p q (r0 p q) (1/r0 p q) (1/s0 p q)
      (by linarith : 0 < q) hr (by positivity) (by positivity) rfl hrel ε hε

/-- The remaining finite endpoint obligation is ONLY the existence of
a sign assignment with the stated weak-column norm bound. The coefficient
estimate is discharged by the preceding theorem. No operator-norm
estimate is assumed to have been proved by this conditional result. -/
theorem bennett_endpoint_of_dyadic_weak_bound
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    (D : ℝ) (hD : 0 < D)
    (hweak : ∀ L : ℕ, 0 < L →
      ∃ ε : Fin (2^(2*L)) → (l : Fin L) →
        Fin (2^l.val) → Fin (dyadicRows L (1/s0 p q) l) → ℝ,
        (∀ i l j k, |ε i l j k| = 1) ∧
        MatrixWeakBound p (s0 p q) (criticalDyadicMatrix L p q ε)
          (D * (L : ℝ)^(1/p-1/2))) :
    ¬ UniformFiniteSumming p q (r0 p q) (s0 p q) := by
  rintro ⟨C, hC, hbound⟩
  let c : ℝ := (2 : ℝ)^(-(1/r0 p q)/(2*(1/s0 p q)))
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hgap : 0 < 1/q - (1/p-1/2) := by
    linarith [(bennett_growth_exponent hp hpq hq).2]
  apply no_uniform_positive_power c (1/q-(1/p-1/2)) (C*D) hc hgap
  intro L
  by_cases hL : L = 0
  · subst L
    simp only [Nat.cast_zero]
    rw [Real.zero_rpow (ne_of_gt hgap), mul_zero]
    exact mul_nonneg hC.le hD.le
  · have hLnat : 0 < L := Nat.pos_of_ne_zero hL
    have hLreal : 0 < (L : ℝ) := by exact_mod_cast hLnat
    obtain ⟨ε, hε, hw⟩ := hweak L hLnat
    have hlo := critical_dyadic_coefficient_lower p q hp hpq hq L ε hε
    have hpow : 0 < (L : ℝ)^(1/p-1/2) := Real.rpow_pos_of_pos hLreal _
    have hhi := hbound (Fin (2^(2*L))) (CriticalDyadicRow L p q)
      (criticalDyadicMatrix L p q ε) (D * (L : ℝ)^(1/p-1/2))
      (mul_nonneg hD.le hpow.le) hw
    apply (mul_le_mul_right hpow).mp
    calc
      (c * (L : ℝ)^(1/q-(1/p-1/2))) * (L : ℝ)^(1/p-1/2) =
          c * (L : ℝ)^(1/q) := by
        rw [mul_assoc, ← Real.rpow_add hLreal]
        congr 2
        ring
      _ ≤ mixedColumnNorm (r0 p q) q (criticalDyadicMatrix L p q ε) := hlo
      _ ≤ C * (D * (L : ℝ)^(1/p-1/2)) := hhi
      _ = (C*D) * (L : ℝ)^(1/p-1/2) := by ring

#print axioms critical_dyadic_coefficient_lower
#print axioms bennett_endpoint_of_dyadic_weak_bound
end Bennett

/-! Finite-support embedding into the actual Mathlib sequence space.
The exact dual unit-ball representation remains a separate obligation. -/
namespace Bennett
open scoped BigOperators

noncomputable def extendFiniteSequence {n : ℕ} (p : ℝ)
    (x : Fin n → ℝ) : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) :=
  ∑ k ∈ Finset.range n, lp.single (ENNReal.ofReal p) k
    (if h : k < n then x ⟨k,h⟩ else 0)

/-- Zero extension preserves the exact finite l_p norm. -/
theorem extend_finite_sequence_norm {n : ℕ} (p : ℝ) (hp : 0 < p)
    (x : Fin n → ℝ) :
    ‖extendFiniteSequence p x‖ = finiteLp p x := by
  have hreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hpow := lp.norm_sum_single
    (show 0 < (ENNReal.ofReal p).toReal by rw [hreal]; exact hp)
    (fun k : ℕ => if h : k < n then x ⟨k,h⟩ else 0) (Finset.range n)
  rw [hreal] at hpow
  change ‖extendFiniteSequence p x‖^p = _ at hpow
  have hsum : (∑ k ∈ Finset.range n,
      ‖if h : k < n then x ⟨k,h⟩ else 0‖^p) =
      ∑ k : Fin n, |x k|^p := by
    classical
    refine Finset.sum_bij (fun k hk => (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
      (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      exact congrArg Fin.val hab
    · intro k _
      exact ⟨k.val, Finset.mem_range.mpr k.isLt, by cases k; rfl⟩
    · intro k hk
      simp [Finset.mem_range.mp hk, Real.norm_eq_abs]
  rw [hsum] at hpow
  unfold finiteLp
  have he : p*(1/p) = 1 := by field_simp [hp.ne']
  calc
    ‖extendFiniteSequence p x‖ = (‖extendFiniteSequence p x‖^p)^(1/p) := by
      rw [← Real.rpow_mul (lp.norm_nonneg' (extendFiniteSequence p x)), he, Real.rpow_one]
    _ = _ := by rw [hpow]

/-- Restrict any linear functional on the actual sequence space to
the finitely supported coordinate vectors. -/
theorem extend_finite_sequence_pairing {n : ℕ} (p : ℝ)
    (x : Fin n → ℝ)
    (φ : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →ₗ[ℝ] ℝ) :
    φ (extendFiniteSequence p x) =
      ∑ k : Fin n, x k * φ (lp.single (ENNReal.ofReal p) k.val 1) := by
  unfold extendFiniteSequence
  classical
  rw [map_sum]
  refine Finset.sum_bij (fun k hk => (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
    (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    exact congrArg Fin.val hab
  · intro k _
    exact ⟨k.val, Finset.mem_range.mpr k.isLt, by cases k; rfl⟩
  · intro k hk
    rw [dif_pos (Finset.mem_range.mp hk)]
    have he : lp.single (E := fun _ : ℕ => ℝ) (ENNReal.ofReal p) k
        (x ⟨k,Finset.mem_range.mp hk⟩) =
        x ⟨k,Finset.mem_range.mp hk⟩ • lp.single (ENNReal.ofReal p) k 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [he, map_smul, smul_eq_mul]

#print axioms extend_finite_sequence_norm
#print axioms extend_finite_sequence_pairing
end Bennett


/-! The actual real sequence-space inclusion and the finite-exponent
summing property, written in the upper-bound form of the weak norm.
The dual unit-ball estimate is a named, explicit open dependency. -/
namespace Bennett
open scoped BigOperators

abbrev RealSequenceSpace (p : ℝ) :=
  lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)

def realSequenceInclusion (p q : ℝ) (hpq : p ≤ q)
    (x : RealSequenceSpace p) : RealSequenceSpace q :=
  ⟨(x : ℕ → ℝ), (lp.memℓp x).of_exponent_ge (ENNReal.ofReal_le_ofReal hpq)⟩

/-- The inclusion commutes with zero extension. -/
theorem real_inclusion_extend {n : ℕ} (p q : ℝ) (hpq : p ≤ q)
    (x : Fin n → ℝ) :
    realSequenceInclusion p q hpq (extendFiniteSequence p x) =
      extendFiniteSequence q x := by
  apply lp.ext
  simp only [realSequenceInclusion, extendFiniteSequence, lp.coeFn_sum, lp.coeFn_single]

/-- For finite exponents, the summing inequality with the weak
norm specified by every nonnegative upper bound K. This formulation
avoids a separate supremum construction; its equivalence to the
supremum formulation still requires boundedness of the weak norm. -/
def RealInclusionSumming (p q r s : ℝ) (hpq : p ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (x : Fin N → RealSequenceSpace p) (K : ℝ),
      0 ≤ K →
      (∀ φ : RealSequenceSpace p →L[ℝ] ℝ, ‖φ‖ ≤ 1 →
        finiteLp s (fun i => φ (x i)) ≤ K) →
      (∑ i, ‖realSequenceInclusion p q hpq (x i)‖^r)^(1/r) ≤ C*K

/-- Necessity of the finite matrix inequality for the actual inclusion,
conditional only on the finite restriction estimate for unit
continuous linear functionals (the missing duality leaf). -/
theorem real_summing_implies_fin_matrix_bound
    (p q r s : ℝ) (_hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hdual : ∀ (M : ℕ) (φ : RealSequenceSpace p →L[ℝ] ℝ),
      ‖φ‖ ≤ 1 →
      finiteLp (p/(p-1))
        (fun k : Fin M => φ (lp.single (ENNReal.ofReal p) k.val 1)) ≤ 1)
    (hsum : RealInclusionSumming p q r s hpq) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N M : ℕ) (A : Fin M → Fin N → ℝ) (K : ℝ),
      0 ≤ K → MatrixWeakBound p s A K → mixedColumnNorm r q A ≤ C*K := by
  obtain ⟨C, hC, hbound⟩ := hsum
  refine ⟨C, hC, ?_⟩
  intro N M A K hK hw
  let x : Fin N → RealSequenceSpace p :=
    fun i => extendFiniteSequence p (fun j => A j i)
  have hx : ∀ φ : RealSequenceSpace p →L[ℝ] ℝ, ‖φ‖ ≤ 1 →
      finiteLp s (fun i => φ (x i)) ≤ K := by
    intro φ hφ
    let y : Fin M → ℝ := fun j => φ (lp.single (ENNReal.ofReal p) j.val 1)
    have hy := hdual M φ hφ
    have he : (fun i => φ (x i)) = (fun i => ∑ j, A j i * y j) := by
      funext i
      exact extend_finite_sequence_pairing p (fun j => A j i) φ.toLinearMap
    rw [he]
    exact hw y hy
  have hh := hbound N x K hK hx
  have he : ∀ i, ‖realSequenceInclusion p q hpq (x i)‖ =
      finiteLp q (fun j => A j i) := by
    intro i
    dsimp [x]
    rw [real_inclusion_extend, extend_finite_sequence_norm q hq]
  simpa only [mixedColumnNorm, he] using hh

#print axioms real_inclusion_extend
#print axioms real_summing_implies_fin_matrix_bound
end Bennett

/-! The dual restriction estimate needed by the endpoint. Only the
finite norming-vector argument is needed, not infinite-dimensional
duality or a representation theorem for the entire dual space. -/
namespace Bennett
open scoped BigOperators

theorem finite_dual_restriction
    (p : ℝ) (hp : 1 < p) (M : ℕ)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : RealSequenceSpace p →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) :
    finiteLp (p/(p-1))
      (fun k : Fin M => φ (lp.single (ENNReal.ofReal p) k.val 1)) ≤ 1 := by
  let a : ℝ := p/(p-1)
  have hp0 : 0 < p := by linarith
  have ha : 1 < a := by
    dsimp [a]
    exact (lt_div_iff₀ (sub_pos.mpr hp)).2 (by linarith)
  have hrel : (a-1)*p = a := by
    dsimp [a]
    field_simp [ne_of_gt (sub_pos.mpr hp)]
  let y : Fin M → ℝ := fun k => φ (lp.single (ENNReal.ofReal p) k.val 1)
  let x : Fin M → ℝ := fun k =>
    if 0 ≤ y k then |y k|^(a-1) else -(|y k|^(a-1))
  let S : ℝ := ∑ k : Fin M, |y k|^a
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _
  have habs : ∀ k, |x k| = |y k|^(a-1) := by
    intro k
    dsimp [x]
    split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (y k)) (a-1))]
  have hprod : ∀ k, x k * y k = |y k|^a := by
    intro k
    have hmul : |y k|^(a-1) * |y k| = |y k|^a := by
      calc
        _ = |y k|^(a-1) * |y k|^(1 : ℝ) := by rw [Real.rpow_one]
        _ = |y k|^(a-1+1) := by
          rw [Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith : 0 ≤ a-1) (by norm_num)]
        _ = _ := by congr 1; ring
    dsimp [x]
    split_ifs with h
    · simpa only [abs_of_nonneg h] using hmul
    · have h' : y k < 0 := lt_of_not_ge h
      rw [← hmul, abs_of_neg h']
      ring
  have hxnorm : finiteLp p x = S^(1/p) := by
    unfold finiteLp S
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [habs, ← Real.rpow_mul (abs_nonneg _), hrel]
  have hpair : φ (extendFiniteSequence p x) = S := by
    calc
      _ = ∑ k, x k * y k := extend_finite_sequence_pairing p x φ.toLinearMap
      _ = S := Finset.sum_congr rfl (fun k _ => hprod k)
  have hbound := φ.le_opNorm (extendFiniteSequence p x)
  rw [hpair, Real.norm_eq_abs, abs_of_nonneg hS,
    extend_finite_sequence_norm p hp0, hxnorm] at hbound
  have hle : S ≤ S^(1/p) :=
    hbound.trans (mul_le_of_le_one_left (Real.rpow_nonneg hS _) hφ)
  have hSone : S ≤ 1 := by
    by_cases h : S ≤ 1
    · exact h
    · have hlt : 1/p < (1 : ℝ) := (div_lt_iff₀ hp0).2 (by simpa using hp)
      have hbad := Real.rpow_lt_rpow_of_exponent_lt (lt_of_not_ge h) hlt
      rw [Real.rpow_one] at hbad
      exact False.elim ((not_lt_of_ge hle) hbad)
  change S^(1/a) ≤ 1
  exact Real.rpow_le_one hS hSone (by positivity)

#print axioms finite_dual_restriction
end Bennett

/-! Close the finite-to-infinite implication by reindexing and
using the manuscript's weak supremum formulation. -/
namespace Bennett
open scoped BigOperators

theorem finiteLp_reindex {I J : Type*} [Fintype I] [Fintype J]
    (p : ℝ) (e : I ≃ J) (x : J → ℝ) :
    finiteLp p (fun i => x (e i)) = finiteLp p x := by
  unfold finiteLp
  rw [e.sum_comp (fun j => |x j|^p)]

theorem real_summing_implies_uniform_finite
    (p q r s : ℝ) (hp : 1 < p) (hpq : p ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hsum : RealInclusionSumming p q r s hpq) :
    UniformFiniteSumming p q r s := by
  classical
  obtain ⟨C, hC, hbound⟩ := real_summing_implies_fin_matrix_bound p q r s
    (by linarith) (by linarith) hpq (fun M φ hφ => finite_dual_restriction p hp M φ hφ) hsum
  refine ⟨C,hC,?_⟩
  intro I J _ _ A K hK hw
  let ei := (Fintype.equivFin I).symm
  let ej := (Fintype.equivFin J).symm
  let B : Fin (Fintype.card J) → Fin (Fintype.card I) → ℝ :=
    fun j i => A (ej j) (ei i)
  have hBw : MatrixWeakBound p s B K := by
    intro y hy
    let z : J → ℝ := fun j => y (ej.symm j)
    have hz : finiteLp (p/(p-1)) z ≤ 1 := by
      dsimp [z]
      rw [finiteLp_reindex]
      exact hy
    have hh := hw z hz
    have he : (fun i => ∑ j, B j i * y j) =
        (fun i => ∑ j : J, A j (ei i) * z j) := by
      funext i
      dsimp [B]
      calc
        _ = ∑ j : Fin (Fintype.card J), A (ej j) (ei i) * z (ej j) := by
          apply Finset.sum_congr rfl
          intro j _
          simp [z]
        _ = _ := ej.sum_comp (fun j : J => A j (ei i) * z j)
    rw [he]
    exact (le_of_eq (finiteLp_reindex s ei (fun i : I => ∑ j, A j i * z j))).trans hh
  have hmix : mixedColumnNorm r q B = mixedColumnNorm r q A := by
    unfold mixedColumnNorm
    have he : ∀ i : Fin (Fintype.card I),
        finiteLp q (fun j => B j i) = finiteLp q (fun j => A j (ei i)) := by
      intro i
      exact finiteLp_reindex q ej (fun j => A j (ei i))
    simp only [he]
    rw [ei.sum_comp (fun i => (finiteLp q (fun j => A j i))^r)]
  rw [← hmix]
  exact hbound _ _ B K hK hBw

/-- The literal supremum form of the manuscript's finite-exponent
summing property on the actual real sequence spaces. -/
def RealInclusionSummingSup (p q r s : ℝ) (hpq : p ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (x : Fin N → RealSequenceSpace p),
      (∑ i, ‖realSequenceInclusion p q hpq (x i)‖^r)^(1/r) ≤
        C * sSup (Set.range (fun φ : {φ : RealSequenceSpace p →L[ℝ] ℝ // ‖φ‖ ≤ 1} =>
          finiteLp s (fun i => φ.val (x i))))

theorem real_summing_sup_implies_upper_bound
    (p q r s : ℝ) (hpq : p ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hsum : RealInclusionSummingSup p q r s hpq) :
    RealInclusionSumming p q r s hpq := by
  obtain ⟨C,hC,hbound⟩ := hsum
  refine ⟨C,hC,?_⟩
  intro N x K _hK hw
  have hsup : sSup (Set.range (fun φ : {φ : RealSequenceSpace p →L[ℝ] ℝ // ‖φ‖ ≤ 1} =>
      finiteLp s (fun i => φ.val (x i)))) ≤ K := by
    apply csSup_le
    · exact ⟨_, ⟨⟨0, by simp⟩, rfl⟩⟩
    · rintro _ ⟨φ,rfl⟩
      exact hw φ.val φ.property
  exact (hbound N x).trans (mul_le_mul_of_nonneg_left hsup hC.le)

/-- The real Bennett conjecture follows from the sole signed dyadic
weak-bound estimate; all preceding deterministic and duality
reductions are invoked explicitly. Conditional until hweak is proved. -/
theorem real_bennett_endpoint_of_dyadic_weak_bound
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (D : ℝ) (hD : 0 < D)
    (hweak : ∀ L : ℕ, 0 < L →
      ∃ ε : Fin (2^(2*L)) → (l : Fin L) →
        Fin (2^l.val) → Fin (dyadicRows L (1/s0 p q) l) → ℝ,
        (∀ i l j k, |ε i l j k| = 1) ∧
        MatrixWeakBound p (s0 p q) (criticalDyadicMatrix L p q ε)
          (D * (L : ℝ)^(1/p-1/2))) :
    ¬ RealInclusionSummingSup p q (r0 p q) (s0 p q) hpq.le := by
  intro h
  exact bennett_endpoint_of_dyadic_weak_bound p q hp hpq hq D hD hweak
    (real_summing_implies_uniform_finite p q (r0 p q) (s0 p q) hp hpq.le
      (real_summing_sup_implies_upper_bound p q (r0 p q) (s0 p q) hpq.le h))

#print axioms finiteLp_reindex
#print axioms real_summing_implies_uniform_finite
#print axioms real_summing_sup_implies_upper_bound
#print axioms real_bennett_endpoint_of_dyadic_weak_bound
end Bennett


/-! Complexification of the finite weak-column estimate. The norm on
complex coefficient vectors is the genuine finite l_p norm. -/
namespace Bennett
open scoped BigOperators

noncomputable def finiteComplexLp {I : Type*} [Fintype I]
    (p : ℝ) (z : I → ℂ) : ℝ :=
  (∑ i, ‖z i‖^p)^(1/p)

theorem finiteLp_mono_abs {I : Type*} [Fintype I]
    (p : ℝ) (hp : 0 < p) (x y : I → ℝ)
    (h : ∀ i, |x i| ≤ |y i|) :
    finiteLp p x ≤ finiteLp p y := by
  unfold finiteLp
  apply Real.rpow_le_rpow
  · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  · exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (h i) hp.le
  · positivity

theorem finite_real_part_le_complex {I : Type*} [Fintype I]
    (p : ℝ) (hp : 0 < p) (z : I → ℂ) :
    finiteLp p (fun i => (z i).re) ≤ finiteComplexLp p z := by
  unfold finiteLp finiteComplexLp
  apply Real.rpow_le_rpow
  · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  · exact Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) hp.le
  · positivity

theorem finite_imag_part_le_complex {I : Type*} [Fintype I]
    (p : ℝ) (hp : 0 < p) (z : I → ℂ) :
    finiteLp p (fun i => (z i).im) ≤ finiteComplexLp p z := by
  unfold finiteLp finiteComplexLp
  apply Real.rpow_le_rpow
  · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  · exact Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) hp.le
  · positivity

theorem finite_complex_of_real {I : Type*} [Fintype I]
    (p : ℝ) (x : I → ℝ) :
    finiteComplexLp p (fun i => (x i : ℂ)) = finiteLp p x := by
  simp only [finiteComplexLp, finiteLp, Complex.norm_real, Real.norm_eq_abs]

/-- Minkowski on the actual finite PiLp space. -/
theorem finite_complex_lp_add_le {I : Type*} [Fintype I]
    (p : ℝ) (hp : 1 ≤ p) (x y : I → ℂ) :
    finiteComplexLp p (fun i => x i + y i) ≤
      finiteComplexLp p x + finiteComplexLp p y := by
  let t := ENNReal.ofReal p
  have ht : t.toReal = p := ENNReal.toReal_ofReal (by linarith)
  letI : Fact (1 ≤ t) := ⟨by
    exact ENNReal.one_le_ofReal.mpr hp⟩
  let e := WithLp.equiv t (I → ℂ)
  have hn (z : I → ℂ) : ‖e.symm z‖ = finiteComplexLp p z := by
    rw [PiLp.norm_eq_sum (show 0 < t.toReal by rw [ht]; linarith), ht]
    rfl
  have hh := norm_add_le (e.symm x) (e.symm y)
  change ‖e.symm (fun i => x i + y i)‖ ≤ ‖e.symm x‖ + ‖e.symm y‖ at hh
  simpa only [hn] using hh

/-- The real weak bound controls the complex extension with the exact
factor two used in the manuscript. -/
theorem complexified_matrix_weak_bound {I J : Type*} [Fintype I] [Fintype J]
    (p s : ℝ) (hp : 1 < p) (hs : 1 ≤ s)
    (A : J → I → ℝ) (K : ℝ) (hw : MatrixWeakBound p s A K)
    (z : J → ℂ) (hz : finiteComplexLp (p/(p-1)) z ≤ 1) :
    finiteComplexLp s (fun i => ∑ j, (A j i : ℂ) * z j) ≤ 2*K := by
  have hp' : 0 < p/(p-1) := div_pos (by linarith) (by linarith)
  have hx := hw (fun j => (z j).re)
    ((finite_real_part_le_complex _ hp' z).trans hz)
  have hy := hw (fun j => (z j).im)
    ((finite_imag_part_le_complex _ hp' z).trans hz)
  let x : I → ℝ := fun i => ∑ j, A j i * (z j).re
  let y : I → ℝ := fun i => ∑ j, A j i * (z j).im
  have he : (fun i => ∑ j, (A j i : ℂ) * z j) =
      (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) := by
    funext i
    apply Complex.ext
    · simp [x, y, Complex.mul_re]
    · simp [x, y, Complex.mul_im]
  have hyI : finiteComplexLp s (fun i => (y i : ℂ) * Complex.I) =
      finiteLp s y := by
    simp [finiteComplexLp, finiteLp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [he]
  calc
    _ ≤ finiteComplexLp s (fun i => (x i : ℂ)) +
        finiteComplexLp s (fun i => (y i : ℂ) * Complex.I) :=
      finite_complex_lp_add_le s hs _ _
    _ = finiteLp s x + finiteLp s y := by rw [finite_complex_of_real, hyI]
    _ ≤ 2*K := by
      change finiteLp s x ≤ K at hx
      change finiteLp s y ≤ K at hy
      linarith

#print axioms finiteLp_mono_abs
#print axioms finite_real_part_le_complex
#print axioms finite_imag_part_le_complex
#print axioms finite_complex_of_real
#print axioms finite_complex_lp_add_le
#print axioms complexified_matrix_weak_bound
end Bennett

/-! From an average bound over sign assignments to the precise
signed-matrix witness in the endpoint. This is the finite selection
step after the probabilistic estimates, not their replacement. -/
namespace Bennett
open scoped BigOperators

abbrev CriticalDyadicSigns (L : ℕ) (p q : ℝ) :=
  (i : Fin (2^(2*L))) → (l : Fin L) →
    Fin (2^l.val) → Fin (dyadicRows L (1/s0 p q) l) → Bool

def realDyadicSigns {L : ℕ} {p q : ℝ} (e : CriticalDyadicSigns L p q) :
    Fin (2^(2*L)) → (l : Fin L) →
    Fin (2^l.val) → Fin (dyadicRows L (1/s0 p q) l) → ℝ :=
  fun i l j k => if e i l j k then 1 else -1

theorem real_dyadic_signs_abs {L : ℕ} {p q : ℝ}
    (e : CriticalDyadicSigns L p q) (i : Fin (2^(2*L))) (l : Fin L)
    (j : Fin (2^l.val)) (k : Fin (dyadicRows L (1/s0 p q) l)) :
    |realDyadicSigns e i l j k| = 1 := by
  unfold realDyadicSigns
  split_ifs <;> norm_num

/-- The finite average of a family of real numbers bounds at least
one of its members. Stated in sum form to avoid division by zero. -/
theorem exists_le_of_finite_average {E : Type*} [Fintype E] [Nonempty E]
    (F : E → ℝ) (K : ℝ) (h : (∑ e, F e) ≤ (Fintype.card E : ℝ)*K) :
    ∃ e, F e ≤ K := by
  classical
  by_contra hn
  have ht : ∀ e : E, K < F e := by
    intro e
    exact lt_of_not_ge (fun he => hn ⟨e,he⟩)
  have hs : 0 < ∑ e : E, (F e-K) :=
    Finset.sum_pos (fun e _ => sub_pos.mpr (ht e)) Finset.univ_nonempty
  rw [Finset.sum_sub_distrib] at hs
  have he : (∑ _e : E, K) = (Fintype.card E : ℝ)*K := by simp
  rw [he] at hs
  linarith

/-- The precise sign-existence leaf is reduced to an upper estimate
for the uniform average of bounds for the same dyadic matrices. -/
theorem dyadic_weak_bound_of_sign_average (L : ℕ) (p q K : ℝ)
    (F : CriticalDyadicSigns L p q → ℝ)
    (hF : ∀ e, MatrixWeakBound p (s0 p q)
      (criticalDyadicMatrix L p q (realDyadicSigns e)) (F e))
    (havg : (∑ e, F e) ≤ (Fintype.card (CriticalDyadicSigns L p q) : ℝ)*K) :
    ∃ e : CriticalDyadicSigns L p q,
      MatrixWeakBound p (s0 p q)
        (criticalDyadicMatrix L p q (realDyadicSigns e)) K := by
  letI : Nonempty (CriticalDyadicSigns L p q) := ⟨fun _ _ _ _ => false⟩
  obtain ⟨e,he⟩ := exists_le_of_finite_average F K havg
  exact ⟨e,fun y hy => (hF e y hy).trans he⟩

#print axioms real_dyadic_signs_abs
#print axioms exists_le_of_finite_average
#print axioms dyadic_weak_bound_of_sign_average
end Bennett


/-! Deterministic V-bound: a finite nonnegative kernel with uniformly
bounded row and column masses is bounded on l_u. This is the exact
power-form of the Young convolution estimate needed by the dyadic
tail, avoiding infinite sums and extension by zero. -/
namespace Bennett
open scoped BigOperators

theorem weighted_kernel_power_bound {I J : Type*} [Fintype I] [Fintype J]
    (u : ℝ) (hu : 1 ≤ u) (K : ℝ) (hK : 0 ≤ K)
    (w : I → J → ℝ) (B : J → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hB : ∀ j, 0 ≤ B j)
    (hrow : ∀ i, (∑ j, w i j) ≤ K)
    (hcol : ∀ j, (∑ i, w i j) ≤ K) :
    (∑ i, (∑ j, w i j * B j)^u) ≤ K^u * ∑ j, (B j)^u := by
  have hu0 : 0 < u := by linarith
  have hpow : (1-u⁻¹)*u = u-1 := by
    field_simp [hu0.ne']
  have hinv : u⁻¹*u = 1 := inv_mul_cancel₀ hu0.ne'
  have hlocal : ∀ i, (∑ j, w i j * B j)^u ≤
      K^(u-1) * ∑ j, w i j * (B j)^u := by
    intro i
    let A : ℝ := ∑ j, w i j
    let T : ℝ := ∑ j, w i j * (B j)^u
    have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => hw i j
    have hT : 0 ≤ T := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw i j) (Real.rpow_nonneg (hB j) _)
    have hS : 0 ≤ ∑ j, w i j * B j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (hB j)
    have hh := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hu (w i) B (hw i) hB
    change (∑ j, w i j * B j) ≤ A^(1-u⁻¹)*T^u⁻¹ at hh
    have hh' := Real.rpow_le_rpow hS hh hu0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hT _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hT, hpow, hinv, Real.rpow_one] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hA (hrow i) (by linarith)) hT)
  calc
    _ ≤ ∑ i, K^(u-1) * ∑ j, w i j * (B j)^u :=
      Finset.sum_le_sum fun i _ => hlocal i
    _ = K^(u-1) * ∑ j, (∑ i, w i j) * (B j)^u := by
      simp only [← Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_comm
    _ ≤ K^(u-1) * ∑ j, K * (B j)^u := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hK _)
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hcol j) (Real.rpow_nonneg (hB j) _)
    _ = K^u * ∑ j, (B j)^u := by
      rw [← Finset.mul_sum, ← mul_assoc]
      congr 1
      calc
        _ = K^(u-1)*K^(1 : ℝ) := by rw [Real.rpow_one]
        _ = K^(u-1+1) := by
          rw [Real.rpow_add_of_nonneg hK (by linarith : 0 ≤ u-1) (by norm_num)]
        _ = _ := by congr 1; ring

/-- A geometric upper triangular kernel has uniformly bounded row
and column sums, expressed through its finite geometric sum. -/
theorem geometric_kernel_row_col_bound (n : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ i : Fin n, (∑ j : Fin n, if i ≤ j then ρ^(j.val-i.val) else 0) ≤ 1/(1-ρ)) ∧
    (∀ j : Fin n, (∑ i : Fin n, if i ≤ j then ρ^(j.val-i.val) else 0) ≤ 1/(1-ρ)) := by
  classical
  have hgeom : (∑ k ∈ Finset.range n, ρ^k) ≤ 1/(1-ρ) := by
    have hmul : (∑ k ∈ Finset.range n, ρ^k)*(1-ρ) = 1-ρ^n := by
      have hh := geom_sum_mul ρ n
      linarith
    apply (le_div_iff₀ (sub_pos.mpr hρ1)).2
    rw [hmul]
    linarith [pow_nonneg hρ n]
  constructor
  · intro i
    calc
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), ρ^(j.val-i.val) := by
        rw [Finset.sum_filter]
      _ ≤ ∑ k ∈ Finset.range n, ρ^k := by
        let T := Finset.univ.filter (fun j : Fin n => i ≤ j)
        let f : Fin n → ℕ := fun j => j.val-i.val
        have hf : Set.InjOn f ↑T := by
          intro j hj k hk he
          apply Fin.ext
          have hj' : i.val ≤ j.val := (Finset.mem_filter.mp hj).2
          have hk' : i.val ≤ k.val := (Finset.mem_filter.mp hk).2
          dsimp [f] at he
          omega
        calc
          _ = ∑ k ∈ T.image f, ρ^k := by
            rw [Finset.sum_image hf]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (by
              intro k hk
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt))
            (fun k _ _ => pow_nonneg hρ k)
      _ ≤ _ := hgeom
  · intro j
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ j), ρ^(j.val-i.val) := by
        rw [Finset.sum_filter]
      _ ≤ ∑ k ∈ Finset.range n, ρ^k := by
        let T := Finset.univ.filter (fun i : Fin n => i ≤ j)
        let f : Fin n → ℕ := fun i => j.val-i.val
        have hf : Set.InjOn f ↑T := by
          intro i hi k hk he
          apply Fin.ext
          have hi' : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
          have hk' : k.val ≤ j.val := (Finset.mem_filter.mp hk).2
          dsimp [f] at he
          omega
        calc
          _ = ∑ k ∈ T.image f, ρ^k := by
            rw [Finset.sum_image hf]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (by
              intro k hk
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt))
            (fun k _ _ => pow_nonneg hρ k)
      _ ≤ _ := hgeom

theorem finite_geometric_convolution_power_bound (n : ℕ) (u ρ : ℝ)
    (hu : 1 ≤ u) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (B : Fin n → ℝ) (hB : ∀ j, 0 ≤ B j) :
    (∑ i : Fin n, (∑ j : Fin n,
      (if i ≤ j then ρ^(j.val-i.val) else 0)*B j)^u) ≤
      (1/(1-ρ))^u * ∑ j, (B j)^u := by
  obtain ⟨hr,hc⟩ := geometric_kernel_row_col_bound n ρ hρ hρ1
  exact weighted_kernel_power_bound u hu _ (div_nonneg (by norm_num) (sub_nonneg.mpr hρ1.le))
    (fun i j : Fin n => if i ≤ j then ρ^(j.val-i.val) else 0) B
    (fun i j => by dsimp; split_ifs <;> positivity) hB hr hc

#print axioms weighted_kernel_power_bound
#print axioms geometric_kernel_row_col_bound
#print axioms finite_geometric_convolution_power_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- Shell estimate for the decreasing rearrangement in the V-bound:
a shell of size m whose entries are bounded by t has square mass
at most m*t². The preceding shell supplies the bound on t. -/
theorem dyadic_shell_square_mass {I J : Type*} [Fintype I] [Fintype J]
    (u t : ℝ) (hu : 0 < u) (ht : 0 ≤ t)
    (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, |a i| ≤ t) (hb : ∀ j, t ≤ |b j|) :
    (∑ i, |a i|^2) ≤ (Fintype.card I : ℝ)*t^2 ∧
    (Fintype.card J : ℝ)*t^u ≤ ∑ j, |b j|^u := by
  constructor
  · calc
      _ ≤ ∑ _i : I, t^2 := Finset.sum_le_sum fun i _ => by
        nlinarith [abs_nonneg (a i), ha i]
      _ = _ := by simp
  · calc
      _ = ∑ _j : J, t^u := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
        Real.rpow_le_rpow ht (hb j) hu.le

#print axioms dyadic_shell_square_mass
end Bennett


namespace Bennett
open scoped BigOperators

/-- The square root of a finite sum of squares is bounded by the
sum of the nonnegative shell bounds, as used in dyadic-convolution. -/
theorem shell_tail_l2_le_sum {I : Type*} [Fintype I]
    (A B : I → ℝ) (_hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (h : ∀ i, A i ≤ (B i)^2) :
    Real.sqrt (∑ i, A i) ≤ ∑ i, B i := by
  have hsum : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB i
  have hs : (∑ i, A i) ≤ (∑ i, B i)^2 := by
    calc
      _ ≤ ∑ i, (B i)^2 := Finset.sum_le_sum fun i _ => h i
      _ ≤ ∑ i, B i * (∑ j, B j) := by
        apply Finset.sum_le_sum
        intro i _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)) (hB i)
      _ = _ := by rw [← Finset.sum_mul, pow_two]
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq hsum] at hr
  exact hr

#print axioms shell_tail_l2_le_sum
end Bennett


namespace Bennett
open scoped BigOperators

/-- Assemble the tail estimate with the finite Young bound.
The pointwise shell estimate is an explicit remaining hypothesis. -/
theorem dyadic_tail_power_bound (n : ℕ) (u ρ C : ℝ)
    (hu : 1 ≤ u) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (A B : Fin n → ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    (htail : ∀ i, A i ≤ C * ∑ j : Fin n,
      (if i ≤ j then ρ^(j.val-i.val) else 0)*B j) :
    (∑ i, (A i)^u) ≤ (C * (1/(1-ρ)))^u * ∑ j, (B j)^u := by
  let T : Fin n → ℝ := fun i => ∑ j : Fin n,
    (if i ≤ j then ρ^(j.val-i.val) else 0)*B j
  have hT : ∀ i, 0 ≤ T i := by
    intro i
    dsimp [T]
    apply Finset.sum_nonneg
    intro j _
    split_ifs with hij
    · exact mul_nonneg (pow_nonneg hρ _) (hB j)
    · simp
  have hh := finite_geometric_convolution_power_bound n u ρ hu hρ hρ1 B hB
  change (∑ i, (T i)^u) ≤ (1/(1-ρ))^u * ∑ j, (B j)^u at hh
  calc
    _ ≤ ∑ i, (C*T i)^u := Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (hA i) (htail i) (by linarith)
    _ = C^u * ∑ i, (T i)^u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Real.mul_rpow hC (hT i))
    _ ≤ C^u * ((1/(1-ρ))^u * ∑ j, (B j)^u) :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hC _)
    _ = _ := by
      rw [Real.mul_rpow hC (div_nonneg (by norm_num) (sub_nonneg.mpr hρ1.le)), mul_assoc]

#print axioms dyadic_tail_power_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- Pointwise tail control from individual scaled shell estimates. -/
theorem dyadic_tail_of_scaled_shells (n : ℕ) (ρ C : ℝ)
    (_hρ : 0 ≤ ρ) (_hC : 0 ≤ C)
    (M B : Fin n → ℝ) (hM : ∀ j, 0 ≤ M j)
    (_hB : ∀ j, 0 ≤ B j)
    (scale : Fin n → ℝ) (hs : ∀ i, 0 ≤ scale i)
    (hlocal : ∀ i j : Fin n, i ≤ j →
      scale i * Real.sqrt (M j) ≤ C * ρ^(j.val-i.val) * B j) :
    ∀ i : Fin n, scale i * Real.sqrt (∑ j : Fin n, if i ≤ j then M j else 0) ≤
      C * ∑ j : Fin n, (if i ≤ j then ρ^(j.val-i.val) else 0)*B j := by
  intro i
  have ht := shell_tail_l2_le_sum
    (fun j : Fin n => if i ≤ j then M j else 0)
    (fun j : Fin n => if i ≤ j then Real.sqrt (M j) else 0)
    (fun j => by dsimp; split_ifs <;> simp_all)
    (fun j => by dsimp; split_ifs <;> positivity)
    (fun j => by dsimp; split_ifs <;> simp [Real.sq_sqrt (hM j)])
  calc
    _ ≤ scale i * ∑ j : Fin n, if i ≤ j then Real.sqrt (M j) else 0 :=
      mul_le_mul_of_nonneg_left ht (hs i)
    _ = ∑ j : Fin n, scale i * (if i ≤ j then Real.sqrt (M j) else 0) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ j : Fin n, C * ((if i ≤ j then ρ^(j.val-i.val) else 0)*B j) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i ≤ j
      · simpa [hij, mul_assoc] using hlocal i j hij
      · simp [hij]
    _ = _ := by rw [Finset.mul_sum]

#print axioms dyadic_tail_of_scaled_shells
end Bennett


namespace Bennett
open scoped BigOperators

/-- Combine the pointwise shell bound and Young's inequality in one
statement, retaining only the local scaled shell obligation. -/
theorem dyadic_V_power_of_scaled_shells (n : ℕ) (u ρ C : ℝ)
    (hu : 1 ≤ u) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (M B scale : Fin n → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hB : ∀ j, 0 ≤ B j) (hs : ∀ i, 0 ≤ scale i)
    (hlocal : ∀ i j : Fin n, i ≤ j →
      scale i * Real.sqrt (M j) ≤ C * ρ^(j.val-i.val) * B j) :
    (∑ i : Fin n, (scale i * Real.sqrt
      (∑ j : Fin n, if i ≤ j then M j else 0))^u) ≤
      (C * (1/(1-ρ)))^u * ∑ j, (B j)^u := by
  exact dyadic_tail_power_bound n u ρ C hu hρ hρ1 hC
    (fun i => scale i * Real.sqrt (∑ j : Fin n, if i ≤ j then M j else 0))
    B (fun i => mul_nonneg (hs i) (Real.sqrt_nonneg _)) hB
    (dyadic_tail_of_scaled_shells n ρ C hρ hC M B hM hB scale hs hlocal)

#print axioms dyadic_V_power_of_scaled_shells
end Bennett


namespace Bennett
open scoped BigOperators

/-- Exact cancellation of dyadic scale factors in the tail estimate. -/
theorem dyadic_scale_ratio (δ : ℝ) (i j : ℕ) (hij : i ≤ j) :
    (2 : ℝ)^((i : ℝ)*δ) * (2 : ℝ)^(-(j : ℝ)*δ) =
      ((2 : ℝ)^(-δ))^(j-i) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
  congr 1
  rw [Nat.cast_sub hij]
  ring

/-- The geometric ratio associated with the positive tail exponent. -/
theorem dyadic_tail_ratio_lt_one (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ (2 : ℝ)^(-δ) ∧ (2 : ℝ)^(-δ) < 1 := by
  constructor
  · positivity
  · calc
      _ < (2 : ℝ)^(0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _

#print axioms dyadic_scale_ratio
#print axioms dyadic_tail_ratio_lt_one
end Bennett


namespace Bennett
open scoped BigOperators

/-- Specialization of the deterministic tail bound to the dyadic
weights in the manuscript. Only the individual shell mass bound remains. -/
theorem dyadic_V_power_bound (n : ℕ) (u δ C : ℝ)
    (hu : 1 ≤ u) (hδ : 0 < δ) (hC : 0 ≤ C)
    (M B : Fin n → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hB : ∀ j, 0 ≤ B j)
    (hlocal : ∀ j : Fin n, Real.sqrt (M j) ≤
      C * (2 : ℝ)^(-(j.val : ℝ)*δ) * B j) :
    (∑ i : Fin n, ((2 : ℝ)^((i.val : ℝ)*δ) * Real.sqrt
      (∑ j : Fin n, if i ≤ j then M j else 0))^u) ≤
      (C * (1/(1-(2 : ℝ)^(-δ))))^u * ∑ j, (B j)^u := by
  obtain ⟨hr, hr1⟩ := dyadic_tail_ratio_lt_one δ hδ
  apply dyadic_V_power_of_scaled_shells n u _ C hu hr hr1 hC M B
    (fun i => (2 : ℝ)^((i.val : ℝ)*δ)) hM hB (fun i => by positivity)
  intro i j hij
  calc
    _ ≤ (2 : ℝ)^((i.val : ℝ)*δ) *
        (C * (2 : ℝ)^(-(j.val : ℝ)*δ) * B j) :=
      mul_le_mul_of_nonneg_left (hlocal j) (by positivity)
    _ = C * ((2 : ℝ)^((i.val : ℝ)*δ) *
        (2 : ℝ)^(-(j.val : ℝ)*δ)) * B j := by ring
    _ = _ := by rw [dyadic_scale_ratio δ i.val j.val hij]

#print axioms dyadic_V_power_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- Adjacent shell comparison, with the preceding shell's power mass
represented by its nonnegative u-norm B. -/
theorem shell_mass_of_previous_power (u t m B M : ℝ)
    (hu : 0 < u) (ht : 0 ≤ t) (hm : 0 < m) (hB : 0 ≤ B)
    (hM : M ≤ 2*m*t^2) (hp : m*t^u ≤ B^u) :
    Real.sqrt M ≤ Real.sqrt (2*m) * (B / m^(1/u)) := by
  have hm' : 0 < m^(1/u) := Real.rpow_pos_of_pos hm _
  have hpow : (m^(1/u)*t)^u ≤ B^u := by
    rw [Real.mul_rpow hm'.le ht, ← Real.rpow_mul hm.le]
    have he : 1/u*u = 1 := by field_simp
    rw [he, Real.rpow_one]
    exact hp
  have ht' : m^(1/u)*t ≤ B := by
    by_contra! hh
    exact (not_lt_of_ge hpow)
      (Real.rpow_lt_rpow hB hh hu)
  have hdiv : t ≤ B/m^(1/u) := (le_div_iff₀ hm').2 (by simpa [mul_comm] using ht')
  calc
    _ ≤ Real.sqrt (2*m*t^2) := Real.sqrt_le_sqrt hM
    _ = Real.sqrt (2*m)*t := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2*m), Real.sqrt_sq ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _)

#print axioms shell_mass_of_previous_power
end Bennett


namespace Bennett
open scoped BigOperators

/-- Explicit decay of the adjacent-shell factor at dyadic cardinalities. -/
theorem dyadic_shell_factor (u : ℝ) (k : ℕ) :
    Real.sqrt (2 * (2 : ℝ)^(k : ℝ)) / ((2 : ℝ)^(k : ℝ))^(1/u) =
      Real.sqrt 2 * (2 : ℝ)^(-(k : ℝ)*(1/u-1/2)) := by
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  rw [Real.sqrt_eq_rpow ((2 : ℝ)^(k : ℝ)),
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  rw [mul_div_assoc, ← Real.rpow_sub (by norm_num : 0 < (2 : ℝ))]
  congr 2
  ring

theorem dyadic_shell_decay (u t B M : ℝ) (k : ℕ)
    (hu : 0 < u) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hM : M ≤ 2*(2 : ℝ)^(k : ℝ)*t^2)
    (hp : (2 : ℝ)^(k : ℝ)*t^u ≤ B^u) :
    Real.sqrt M ≤ Real.sqrt 2 * (2 : ℝ)^(-(k : ℝ)*(1/u-1/2))*B := by
  calc
    _ ≤ Real.sqrt (2*(2 : ℝ)^(k : ℝ)) *
        (B / ((2 : ℝ)^(k : ℝ))^(1/u)) :=
      shell_mass_of_previous_power u t _ B M hu ht (by positivity) hB hM hp
    _ = (Real.sqrt (2*(2 : ℝ)^(k : ℝ)) /
        ((2 : ℝ)^(k : ℝ))^(1/u))*B := by ring
    _ = _ := by rw [dyadic_shell_factor]

#print axioms dyadic_shell_factor
#print axioms dyadic_shell_decay
end Bennett


namespace Bennett
open scoped BigOperators

/-- Global dyadic tail estimate directly from adjacent-shell power
masses, with the manuscript's exponent delta. -/
theorem dyadic_V_of_adjacent_masses (n : ℕ) (u : ℝ)
    (hu : 1 ≤ u) (hu2 : u < 2)
    (M B t : Fin n → ℝ)
    (hM : ∀ j, 0 ≤ M j) (hB : ∀ j, 0 ≤ B j)
    (ht : ∀ j, 0 ≤ t j)
    (hm : ∀ j, M j ≤ 2*(2 : ℝ)^(j.val : ℝ)*(t j)^2)
    (hp : ∀ j, (2 : ℝ)^(j.val : ℝ)*(t j)^u ≤ (B j)^u) :
    (∑ i : Fin n, ((2 : ℝ)^((i.val : ℝ)*(1/u-1/2)) *
      Real.sqrt (∑ j : Fin n, if i ≤ j then M j else 0))^u) ≤
      (Real.sqrt 2 * (1/(1-(2 : ℝ)^(-(1/u-1/2)))))^u *
        ∑ j, (B j)^u := by
  have hu0 : 0 < u := by linarith
  have hd : 0 < 1/u-1/2 := by
    have hh : (1 : ℝ)/2 < 1/u := (lt_div_iff₀ hu0).2 (by linarith)
    linarith
  exact dyadic_V_power_bound n u _ _ hu hd (Real.sqrt_nonneg _) M B hM hB
    (fun j => dyadic_shell_decay u (t j) (B j) (M j) j.val hu0
      (ht j) (hB j) (hm j) (hp j))

#print axioms dyadic_V_of_adjacent_masses
end Bennett


namespace Bennett
open scoped BigOperators

/-- Concrete adjacent dyadic shells of a nonnegative decreasing sequence. -/
theorem decreasing_dyadic_adjacent_mass (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : Antitone a) (u : ℝ) (hu : 0 < u)
    (k : ℕ) :
    (∑ i : Fin (2 * 2^k), (a (2*2^k+i.val))^2) ≤
      2*(2 : ℝ)^(k : ℝ)*(a (2*2^k))^2 ∧
    (2 : ℝ)^(k : ℝ)*(a (2*2^k))^u ≤
      ∑ i : Fin (2^k), (a (2^k+i.val))^u := by
  have hh := dyadic_shell_square_mass u (a (2*2^k)) hu (ha _)
    (fun i : Fin (2*2^k) => a (2*2^k+i.val))
    (fun i : Fin (2^k) => a (2^k+i.val))
    (fun i => by rw [abs_of_nonneg (ha _)]; exact hm (by omega))
    (fun i => by rw [abs_of_nonneg (ha _)]; exact hm (by have := i.isLt; omega))
  simpa [abs_of_nonneg (ha _), Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, Real.rpow_natCast] using hh

#print axioms decreasing_dyadic_adjacent_mass
end Bennett


namespace Bennett
open scoped BigOperators

/-- Tail estimate on actual adjacent shells of a decreasing sequence. -/
theorem decreasing_dyadic_V (n : ℕ) (u : ℝ) (hu : 1 ≤ u) (hu2 : u < 2)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hm : Antitone a)
    (B : Fin n → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hpow : ∀ j : Fin n, (B j)^u =
      ∑ i : Fin (2^j.val), (a (2^j.val+i.val))^u) :
    (∑ l : Fin n, ((2 : ℝ)^((l.val : ℝ)*(1/u-1/2)) *
      Real.sqrt (∑ j : Fin n, if l ≤ j then
        (∑ i : Fin (2*2^j.val), (a (2*2^j.val+i.val))^2) else 0))^u) ≤
      (Real.sqrt 2 * (1/(1-(2 : ℝ)^(-(1/u-1/2)))))^u *
        ∑ j, (B j)^u := by
  apply dyadic_V_of_adjacent_masses n u hu hu2
    (fun j => ∑ i : Fin (2*2^j.val), (a (2*2^j.val+i.val))^2)
    B (fun j => a (2*2^j.val))
  · intro j
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · exact hB
  · intro j
    exact ha _
  · intro j
    exact (decreasing_dyadic_adjacent_mass a ha hm u (by linarith) j.val).1
  · intro j
    rw [hpow j]
    exact (decreasing_dyadic_adjacent_mass a ha hm u (by linarith) j.val).2

#print axioms decreasing_dyadic_V
end Bennett


namespace Bennett
open scoped BigOperators

/-- The preceding shell norm can be chosen canonically, rather than
assumed as an additional hypothesis. -/
theorem dyadic_shell_norm_exists (n : ℕ) (u : ℝ) (hu : 0 < u)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ B : Fin n → ℝ, (∀ j, 0 ≤ B j) ∧
      (∀ j : Fin n, (B j)^u =
        ∑ i : Fin (2^j.val), (a (2^j.val+i.val))^u) := by
  let S : Fin n → ℝ := fun j =>
    ∑ i : Fin (2^j.val), (a (2^j.val+i.val))^u
  have hS : ∀ j, 0 ≤ S j := fun j =>
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha _) _
  refine ⟨fun j => (S j)^(1/u), fun j => Real.rpow_nonneg (hS j) _, ?_⟩
  intro j
  change ((S j)^(1/u))^u = S j
  rw [← Real.rpow_mul (hS j)]
  have he : 1/u*u = 1 := by field_simp
  rw [he, Real.rpow_one]

#print axioms dyadic_shell_norm_exists
end Bennett


namespace Bennett
open scoped BigOperators

/-- Eliminate the auxiliary shell norms from the concrete tail bound. -/
theorem decreasing_dyadic_V_explicit (n : ℕ) (u : ℝ)
    (hu : 1 ≤ u) (hu2 : u < 2)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hm : Antitone a) :
    (∑ l : Fin n, ((2 : ℝ)^((l.val : ℝ)*(1/u-1/2)) *
      Real.sqrt (∑ j : Fin n, if l ≤ j then
        (∑ i : Fin (2*2^j.val), (a (2*2^j.val+i.val))^2) else 0))^u) ≤
      (Real.sqrt 2 * (1/(1-(2 : ℝ)^(-(1/u-1/2)))))^u *
        ∑ j : Fin n, ∑ i : Fin (2^j.val), (a (2^j.val+i.val))^u := by
  obtain ⟨B, hB, hp⟩ := dyadic_shell_norm_exists n u (by linarith) a ha
  have h := decreasing_dyadic_V n u hu hu2 a ha hm B hB hp
  simpa only [hp] using h

#print axioms decreasing_dyadic_V_explicit
end Bennett


namespace Bennett
open scoped BigOperators

/-- Finite Gaussian maximum estimate via exponential moments.
No independence is required. The integrated exponential estimate is
the explicit analytic obligation, allowing reuse for centered norms. -/
theorem maximum_bound_of_exp_sum {I : Type*} [Fintype I] [Nonempty I]
    (t v : ℝ) (ht : 0 < t) (x : I → ℝ) (k : I)
    (h : ∑ i, Real.exp (t*x i) ≤
      (Fintype.card I : ℝ)*Real.exp (t^2*v/2)) :
    x k ≤ Real.log (Fintype.card I : ℝ)/t + t*v/2 := by
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : Real.exp (t*x k) ≤ ∑ i, Real.exp (t*x i) :=
    Finset.single_le_sum (fun i _ => Real.exp_nonneg (t*x i)) (Finset.mem_univ k)
  have hh := Real.log_le_log (Real.exp_pos _) (hs.trans h)
  rw [Real.log_exp, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
  have hdiv : x k ≤ (Real.log (Fintype.card I : ℝ) + t^2*v/2)/t :=
    (le_div_iff₀ ht).2 (by linarith)
  calc
    _ ≤ _ := hdiv
    _ = _ := by field_simp; ring

#print axioms maximum_bound_of_exp_sum
end Bennett


namespace Bennett
open scoped BigOperators

/-- Optimized exponential maximum estimate, including the zero-log
case by using a positive logarithmic upper bound. -/
theorem maximum_bound_of_exp_sum_optimized {I : Type*} [Fintype I] [Nonempty I]
    (v H : ℝ) (hv : 0 < v) (hH : 0 < H)
    (hcard : Real.log (Fintype.card I : ℝ) ≤ H)
    (x : I → ℝ) (k : I)
    (h : ∀ t : ℝ, 0 < t → ∑ i, Real.exp (t*x i) ≤
      (Fintype.card I : ℝ)*Real.exp (t^2*v/2)) :
    x k ≤ Real.sqrt (2*H*v) := by
  let t := Real.sqrt (2*H/v)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t^2 = 2*H/v := Real.sq_sqrt (by positivity)
  have hb := maximum_bound_of_exp_sum t v ht x k (h t ht)
  have hh : x k ≤ H/t+t*v/2 :=
    hb.trans (add_le_add_right (div_le_div_of_nonneg_right hcard ht.le) _)
  have he : H/t = t*v/2 := by
    apply (div_eq_iff ht.ne').2
    calc
      H = (2*H/v)*v/2 := by field_simp
      _ = (t*v/2)*t := by rw [← ht2]; ring
  rw [he] at hh
  have hsq : (t*v)^2 = 2*H*v := by
    rw [mul_pow, ht2]
    field_simp
    ring
  have hroot : Real.sqrt (2*H*v) = t*v := by
    rw [← hsq, Real.sqrt_sq (mul_nonneg ht.le hv.le)]
  rw [hroot]
  linarith

#print axioms maximum_bound_of_exp_sum_optimized
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- Integrated exponential bound for a finite family, using the
elementary tangent inequality instead of a separate Jensen API.
The measurable maximum and its integrability are explicit inputs. -/
theorem integrated_maximum_exp_tangent {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : 0 < t) (M : Ω → ℝ) (X : I → Ω → ℝ)
    (hM : Integrable M μ)
    (hE : Integrable (fun ω => ∑ i, Real.exp (t * X i ω)) μ)
    (hdom : ∀ ω, Real.exp (t * M ω) ≤ ∑ i, Real.exp (t * X i ω))
    (B : ℝ) (hB : 0 < B)
    (hmoment : (∫ ω, ∑ i, Real.exp (t * X i ω) ∂μ) ≤ B) :
    (∫ ω, M ω ∂μ) ≤ Real.log B / t := by
  have hlin : Integrable (fun ω => 1 + t*M ω - Real.log B) μ :=
    ((integrable_const 1).add (hM.const_mul t)).sub (integrable_const _)
  have hright : Integrable (fun ω => (∑ i, Real.exp (t*X i ω))/B) μ :=
    hE.div_const B
  have hp : ∀ ω, 1 + t*M ω - Real.log B ≤
      (∑ i, Real.exp (t*X i ω))/B := by
    intro ω
    have h := Real.add_one_le_exp (t*M ω - Real.log B)
    rw [Real.exp_sub, Real.exp_log hB] at h
    linarith only [h, div_le_div_of_nonneg_right (hdom ω) hB.le]
  have hi := integral_mono hlin hright hp
  have hsub : (∫ ω, 1 + t * M ω - Real.log B ∂μ) =
      (∫ ω, 1 + t * M ω ∂μ) - (∫ _ : Ω, Real.log B ∂μ) := by
    exact integral_sub
      (show Integrable (fun ω : Ω => 1 + t * M ω) μ from
        (integrable_const 1).add (hM.const_mul t))
      (show Integrable (fun _ : Ω => Real.log B) μ from integrable_const _)
  have hadd : (∫ ω, 1 + t * M ω ∂μ) =
      (∫ _ : Ω, (1 : ℝ) ∂μ) + (∫ ω, t * M ω ∂μ) := by
    exact integral_add
      (show Integrable (fun _ : Ω => (1 : ℝ)) μ from integrable_const 1)
      (hM.const_mul t)
  have hmul : (∫ ω, t * M ω ∂μ) = t * (∫ ω, M ω ∂μ) :=
    integral_const_mul t M
  have hdiv : (∫ ω, (∑ i, Real.exp (t * X i ω)) / B ∂μ) =
      (∫ ω, ∑ i, Real.exp (t * X i ω) ∂μ) / B := by
    exact integral_div _ _
  change (∫ ω, 1 + t * M ω - Real.log B ∂μ) ≤
    (∫ ω, (∑ i, Real.exp (t * X i ω)) / B ∂μ) at hi
  rw [hsub, hadd, hmul, hdiv] at hi
  simp at hi
  have hb := (div_le_iff₀ hB).2 (show
    (∫ ω, ∑ i, Real.exp (t*X i ω) ∂μ) ≤ 1*B by simpa using hmoment)
  apply (le_div_iff₀ ht).2
  linarith

#print axioms integrated_maximum_exp_tangent
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Exact exponential sum for standard Gaussian marginals, without
any independence assumption. -/
theorem gaussian_family_exp_sum {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → ℝ)
    (hX : ∀ i, Measure.map (X i) μ = gaussianReal 0 1)
    (t : ℝ) :
    (∫ ω, ∑ i, Real.exp (t * X i ω) ∂μ) =
      (Fintype.card I : ℝ) * Real.exp (t^2/2) := by
  classical
  rw [integral_finset_sum]
  · have he : ∀ i, (∫ ω, Real.exp (t * X i ω) ∂μ) =
        Real.exp (t^2/2) := by
      intro i
      change mgf (X i) μ t = _
      simpa using mgf_gaussianReal (hX i) t
    simp [he, mul_comm]
  · intro i _
    exact gaussian_exp_integrable μ (X i) (hX i) t

#print axioms gaussian_family_exp_sum
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Expected maximum of a finite standard Gaussian family, without
independence. Attainment and integrability of the maximum are explicit. -/
theorem gaussian_expected_maximum_bound {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → ℝ)
    (hX : ∀ i, Measure.map (X i) μ = gaussianReal 0 1)
    (M : Ω → ℝ) (hM : Integrable M μ)
    (hatt : ∀ ω, ∃ i, M ω = X i ω)
    (t : ℝ) (ht : 0 < t) :
    (∫ ω, M ω ∂μ) ≤ Real.log (Fintype.card I : ℝ)/t + t/2 := by
  classical
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hE : Integrable (fun ω => ∑ i, Real.exp (t * X i ω)) μ :=
    integrable_finset_sum Finset.univ
      (fun i _ => gaussian_exp_integrable μ (X i) (hX i) t)
  have hdom : ∀ ω, Real.exp (t * M ω) ≤ ∑ i, Real.exp (t * X i ω) := by
    intro ω
    obtain ⟨i, hi⟩ := hatt ω
    rw [hi]
    exact Finset.single_le_sum (fun j _ => Real.exp_nonneg (t * X j ω))
      (Finset.mem_univ i)
  have hb := integrated_maximum_exp_tangent μ t ht M X hM hE hdom
    ((Fintype.card I : ℝ) * Real.exp (t^2/2))
    (mul_pos hc (Real.exp_pos _))
    (le_of_eq (gaussian_family_exp_sum μ X hX t))
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hb
  calc
    _ ≤ _ := hb
    _ = _ := by field_simp; ring

/-- The optimized expectation estimate, valid also for singleton families
by taking any positive upper bound on the logarithm of cardinality. -/
theorem gaussian_expected_maximum_optimized {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → ℝ)
    (hX : ∀ i, Measure.map (X i) μ = gaussianReal 0 1)
    (M : Ω → ℝ) (hM : Integrable M μ)
    (hatt : ∀ ω, ∃ i, M ω = X i ω)
    (H : ℝ) (hH : 0 < H) (hc : Real.log (Fintype.card I : ℝ) ≤ H) :
    (∫ ω, M ω ∂μ) ≤ Real.sqrt (2*H) := by
  let t := Real.sqrt (2*H)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t^2 = 2*H := Real.sq_sqrt (by positivity)
  have he : H/t = t/2 := by
    apply (div_eq_iff ht.ne').2
    nlinarith only [ht2]
  have hb := gaussian_expected_maximum_bound μ X hX M hM hatt t ht
  have h := hb.trans (add_le_add_right (div_le_div_of_nonneg_right hc ht.le) _)
  rw [he] at h
  change (∫ ω, M ω ∂μ) ≤ t
  linarith

#print axioms gaussian_expected_maximum_bound
#print axioms gaussian_expected_maximum_optimized
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- A measurable selector of finitely many standard Gaussian variables
is integrable; in particular this removes the separate integrability
obligation for a measurable finite maximum. -/
theorem gaussian_finite_selector_integrable {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → ℝ)
    (hX : ∀ i, Measure.map (X i) μ = gaussianReal 0 1)
    (M : Ω → ℝ) (hm : AEStronglyMeasurable M μ)
    (hatt : ∀ ω, ∃ i, M ω = X i ω) :
    Integrable M μ := by
  classical
  have hx : ∀ i, Integrable (X i) μ := by
    intro i
    simpa using gaussian_power_integrable μ (X i) (hX i) 1
  have hsum : Integrable (fun ω => ∑ i, ‖X i ω‖) μ :=
    integrable_finset_sum Finset.univ (fun i _ => (hx i).norm)
  apply hsum.mono' hm
  filter_upwards with ω
  obtain ⟨i, hi⟩ := hatt ω
  rw [hi]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (X j ω))
    (Finset.mem_univ i)

/-- Optimized Gaussian estimate with no separate integrability hypothesis. -/
theorem gaussian_measurable_maximum_optimized {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → ℝ)
    (hX : ∀ i, Measure.map (X i) μ = gaussianReal 0 1)
    (M : Ω → ℝ) (hm : AEStronglyMeasurable M μ)
    (hatt : ∀ ω, ∃ i, M ω = X i ω)
    (H : ℝ) (hH : 0 < H) (hc : Real.log (Fintype.card I : ℝ) ≤ H) :
    (∫ ω, M ω ∂μ) ≤ Real.sqrt (2*H) :=
  gaussian_expected_maximum_optimized μ X hX M
    (gaussian_finite_selector_integrable μ X hX M hm hatt) hatt H hH hc

#print axioms gaussian_finite_selector_integrable
#print axioms gaussian_measurable_maximum_optimized
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- Passage from comparison of integrated soft maxima to comparison of
integrated actual maxima. The remaining analytic comparison is isolated
in hcompare; no Gaussian interpolation theorem is assumed certified. -/
theorem integrated_softmax_comparison {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : I → Ω → ℝ) (M N : Ω → ℝ)
    (hM : Integrable M μ) (hN : Integrable N μ)
    (hX : ∀ ω, ∃ k : I, M ω = X k ω ∧ ∀ i, X i ω ≤ X k ω)
    (hY : ∀ ω, ∃ k : I, N ω = Y k ω ∧ ∀ i, Y i ω ≤ Y k ω)
    (hSX : ∀ β : ℝ, 0 < β →
      Integrable (fun ω => smoothMaximum β (fun i => X i ω)) μ)
    (hSY : ∀ β : ℝ, 0 < β →
      Integrable (fun ω => smoothMaximum β (fun i => Y i ω)) μ)
    (hcompare : ∀ β : ℝ, 0 < β →
      (∫ ω, smoothMaximum β (fun i => X i ω) ∂μ) ≤
      (∫ ω, smoothMaximum β (fun i => Y i ω) ∂μ)) :
    (∫ ω, M ω ∂μ) ≤ ∫ ω, N ω ∂μ := by
  have hc : (1 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  apply remove_smooth_maximum_error _ _ _ (Real.log_nonneg hc)
  intro β hβ
  have hlo : ∀ ω, M ω ≤ smoothMaximum β (fun i => X i ω) := by
    intro ω
    obtain ⟨k, hk, hm⟩ := hX ω
    rw [hk]
    exact (smooth_maximum_bounds β hβ (fun i => X i ω) k hm).1
  have hhi : ∀ ω, smoothMaximum β (fun i => Y i ω) ≤
      N ω + Real.log (Fintype.card I : ℝ)/β := by
    intro ω
    obtain ⟨k, hk, hm⟩ := hY ω
    rw [hk]
    exact (smooth_maximum_bounds β hβ (fun i => Y i ω) k hm).2
  have hi := integral_mono (hSY β hβ)
    (hN.add (integrable_const (Real.log (Fintype.card I : ℝ)/β))) hhi
  have he : (∫ ω, N ω + Real.log (Fintype.card I : ℝ)/β ∂μ) =
      (∫ ω, N ω ∂μ) + Real.log (Fintype.card I : ℝ)/β := by
    rw [show (∫ ω, N ω + Real.log (Fintype.card I : ℝ)/β ∂μ) =
      (∫ ω, N ω ∂μ) + (∫ _ : Ω, Real.log (Fintype.card I : ℝ)/β ∂μ) from
        integral_add hN (integrable_const _)]
    simp
  exact (integral_mono hM (hSX β hβ) hlo).trans
    ((hcompare β hβ).trans (hi.trans_eq he))

/-- Integrability of a measurable soft maximum follows from the
integrability of the attained maximum and the uniform deterministic
approximation bound. -/
theorem smooth_maximum_integrable_of_maximum {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : ℝ) (hβ : 0 < β)
    (X : I → Ω → ℝ) (M : Ω → ℝ)
    (hM : Integrable M μ)
    (hm : ∀ ω, ∃ k : I, M ω = X k ω ∧ ∀ i, X i ω ≤ X k ω)
    (hS : AEStronglyMeasurable
      (fun ω => smoothMaximum β (fun i => X i ω)) μ) :
    Integrable (fun ω => smoothMaximum β (fun i => X i ω)) μ := by
  have hc : (1 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hC : 0 ≤ Real.log (Fintype.card I : ℝ)/β :=
    div_nonneg (Real.log_nonneg hc) hβ.le
  have hdom : Integrable (fun ω => ‖M ω‖ +
      Real.log (Fintype.card I : ℝ)/β) μ :=
    hM.norm.add (integrable_const _)
  apply hdom.mono' hS
  filter_upwards with ω
  obtain ⟨k, hk, hmax⟩ := hm ω
  have h := smooth_maximum_bounds β hβ (fun i => X i ω) k hmax
  rw [hk]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (X k ω), h.1]
  · linarith [le_abs_self (X k ω), h.2]

#print axioms integrated_softmax_comparison
#print axioms smooth_maximum_integrable_of_maximum
end Bennett


namespace Bennett
open scoped BigOperators

/-- Derivative of the normalizing partition function along any
differentiable finite-dimensional curve. -/
theorem softmax_partition_hasDerivAt {I : Type*} [Fintype I]
    (β t : ℝ) (x : I → ℝ → ℝ) (v : I → ℝ)
    (hx : ∀ i, HasDerivAt (x i) (v i) t) :
    HasDerivAt (fun z => ∑ i, Real.exp (β * x i z))
      (∑ i, Real.exp (β * x i t) * (β * v i)) t := by
  apply HasDerivAt.sum
  intro i _
  exact ((hx i).const_mul β).exp

/-- First derivative of the smooth maximum: the velocity averaged
against the Gibbs weights. This is the pointwise chain rule needed
before differentiation under the Gaussian integral. -/
theorem smooth_maximum_hasDerivAt {I : Type*} [Fintype I] [Nonempty I]
    (β t : ℝ) (hβ : 0 < β) (x : I → ℝ → ℝ) (v : I → ℝ)
    (hx : ∀ i, HasDerivAt (x i) (v i) t) :
    HasDerivAt (fun z => smoothMaximum β (fun i => x i z))
      (∑ i, softmaxWeight β (fun j => x j t) i * v i) t := by
  let S : ℝ := ∑ i, Real.exp (β * x i t)
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hd := ((softmax_partition_hasDerivAt β t x v hx).log hS.ne').div_const β
  have hsum : (∑ i, Real.exp (β * x i t) * (β * v i)) =
      β * ∑ i, Real.exp (β * x i t) * v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hw : (∑ i, softmaxWeight β (fun j => x j t) i * v i) =
      (∑ i, Real.exp (β * x i t) * v i) / S := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change Real.exp (β * x i t) / S * v i =
      (Real.exp (β * x i t) * v i) / S
    ring
  unfold smoothMaximum
  rw [hw]
  convert hd using 1
  change (∑ i, Real.exp (β * x i t) * v i) / S =
    ((∑ i, Real.exp (β * x i t) * (β * v i)) / S) / β
  rw [hsum]
  field_simp [hβ.ne', hS.ne']
  ring

/-- Derivative of an individual Gibbs weight along a differentiable
curve, in the covariance form used by Gaussian integration by parts. -/
theorem softmax_weight_hasDerivAt {I : Type*} [Fintype I] [Nonempty I]
    (β t : ℝ) (x : I → ℝ → ℝ) (v : I → ℝ)
    (hx : ∀ i, HasDerivAt (x i) (v i) t) (k : I) :
    HasDerivAt (fun z => softmaxWeight β (fun i => x i z) k)
      (β * softmaxWeight β (fun i => x i t) k *
        (v k - ∑ i, softmaxWeight β (fun j => x j t) i * v i)) t := by
  let S : ℝ := ∑ i, Real.exp (β * x i t)
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hd := (((hx k).const_mul β).exp).div
    (softmax_partition_hasDerivAt β t x v hx) hS.ne'
  have hsum : (∑ i, Real.exp (β * x i t) * (β * v i)) =
      β * ∑ i, Real.exp (β * x i t) * v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hw : (∑ i, softmaxWeight β (fun j => x j t) i * v i) =
      (∑ i, Real.exp (β * x i t) * v i) / S := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change Real.exp (β * x i t) / S * v i =
      (Real.exp (β * x i t) * v i) / S
    ring
  rw [hw]
  unfold softmaxWeight
  convert hd using 1
  change β * (Real.exp (β * x k t) / S) *
      (v k - (∑ i, Real.exp (β * x i t) * v i) / S) =
    (Real.exp (β * x k t) * (β * v k) * S -
      Real.exp (β * x k t) * (∑ i, Real.exp (β * x i t) * (β * v i))) / S^2
  rw [hsum]
  field_simp [hS.ne']
  ring

#print axioms softmax_partition_hasDerivAt
#print axioms smooth_maximum_hasDerivAt
#print axioms softmax_weight_hasDerivAt
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- Each Gibbs weight is at most one. -/
theorem softmax_weight_le_one {I : Type*} [Fintype I] [Nonempty I]
    (β : ℝ) (x : I → ℝ) (i : I) :
    softmaxWeight β x i ≤ 1 := by
  classical
  have h := Finset.single_le_sum
    (fun j : I => fun _ : j ∈ Finset.univ => softmax_weight_nonneg β x j)
    (Finset.mem_univ i)
  rwa [softmax_weight_sum β x] at h

/-- A uniform pointwise bound for the velocity of the smooth maximum.
It will dominate the difference quotients in the Gaussian integral. -/
theorem softmax_velocity_bound {I : Type*} [Fintype I] [Nonempty I]
    (β : ℝ) (x v : I → ℝ) :
    |∑ i, softmaxWeight β x i * v i| ≤ ∑ i, |v i| := by
  calc
    _ ≤ ∑ i, |softmaxWeight β x i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (softmax_weight_nonneg β x i)]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (softmax_weight_le_one β x i) (abs_nonneg (v i))

/-- Nonnegative derivative of the interpolation functional once the
Gaussian integration-by-parts identity is proved. -/
theorem interpolation_derivative_nonneg {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : MeasureTheory.Measure Ω) (β : ℝ) (hβ : 0 ≤ β)
    (Z : Ω → I → ℝ) (D : I → I → ℝ)
    (hD : ∀ i j, 0 ≤ D i i + D j j - 2 * D i j)
    (F : ℝ → ℝ) (t : ℝ)
    (hderiv : HasDerivAt F (β / 2 *
      ∫ ω, ((∑ i, softmaxWeight β (Z ω) i * D i i) -
        ∑ i, ∑ j, softmaxWeight β (Z ω) i *
          softmaxWeight β (Z ω) j * D i j) ∂μ) t) :
    0 ≤ deriv F t := by
  rw [hderiv.deriv]
  apply mul_nonneg (by positivity)
  exact MeasureTheory.integral_nonneg
    (fun ω => softmax_covariance_contraction_nonneg β (Z ω) D hD)

#print axioms softmax_weight_le_one
#print axioms softmax_velocity_bound
#print axioms interpolation_derivative_nonneg
end Bennett


namespace Bennett
open MeasureTheory

/-- Derivative of the unnormalized standard Gaussian density. -/
theorem standard_gaussian_weight_hasDerivAt (x : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (-(1/2 : ℝ) * z^2))
      (-x * Real.exp (-(1/2 : ℝ) * x^2)) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (-(1/2 : ℝ))).exp
  convert h using 1
  simp only [id_eq]
  ring

/-- One-dimensional Gaussian integration by parts for bounded
differentiable functions with bounded derivative. The normalization
constant cancels on both sides. -/
theorem gaussian_weight_integration_by_parts
    (f g : ℝ → ℝ) (C D : ℝ)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Measurable g)
    (hf : ∀ x, |f x| ≤ C) (hgb : ∀ x, |g x| ≤ D) :
    (∫ x : ℝ, x * f x * Real.exp (-(1/2 : ℝ) * x^2)) =
      ∫ x : ℝ, g x * Real.exp (-(1/2 : ℝ) * x^2) := by
  let w : ℝ → ℝ := fun x => Real.exp (-(1/2 : ℝ) * x^2)
  have hw : Integrable w := integrable_exp_neg_mul_sq (by norm_num)
  have hxw : Integrable (fun x : ℝ => x * w x) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  have hwm : Measurable w := by
    dsimp [w]
    fun_prop
  have hfm : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).measurable
  have hw0 : ∀ x, 0 ≤ w x := fun x => Real.exp_nonneg _
  have hfw : Integrable (fun x => f x * w x) := by
    apply (hw.const_mul C).mono' (hfm.mul hwm).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)]
    exact mul_le_mul_of_nonneg_right (hf x) (hw0 x)
  have hgw : Integrable (fun x => g x * w x) := by
    apply (hw.const_mul D).mono' (hg.mul hwm).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)]
    exact mul_le_mul_of_nonneg_right (hgb x) (hw0 x)
  have hxfw : Integrable (fun x => x * f x * w x) := by
    apply (hxw.norm.const_mul C).mono'
      ((measurable_id.mul hfm).mul hwm).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hw0 x)]
    calc
      |x| * |f x| * w x ≤ |x| * C * w x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg x)) (hw0 x)
      _ = C * (|x| * w x) := by ring
  have hp : ∀ x : ℝ, HasDerivAt (fun y => f y * w y)
      (g x * w x - x * f x * w x) x := by
    intro x
    have h := (hd x).mul (standard_gaussian_weight_hasDerivAt x)
    convert h using 1
    change g x * w x - x * f x * w x =
      g x * w x + f x * (-x * w x)
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hp
    (hgw.sub hxfw) hfw
  have he : (∫ x : ℝ, g x * w x - x * f x * w x) =
      (∫ x : ℝ, g x * w x) - (∫ x : ℝ, x * f x * w x) :=
    integral_sub hgw hxfw
  rw [he] at hz
  change (∫ x : ℝ, x * f x * w x) = ∫ x : ℝ, g x * w x
  linarith

#print axioms standard_gaussian_weight_hasDerivAt
#print axioms gaussian_weight_integration_by_parts
end Bennett


namespace Bennett
open MeasureTheory ProbabilityTheory

/-- Integration by parts for the actual standard Gaussian probability
measure of Mathlib, rather than the unnormalized Lebesgue density. -/
theorem standard_gaussian_integration_by_parts
    (f g : ℝ → ℝ) (C D : ℝ)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Measurable g)
    (hf : ∀ x, |f x| ≤ C) (hgb : ∀ x, |g x| ≤ D) :
    (∫ x : ℝ, x * f x ∂(gaussianReal 0 1)) =
      ∫ x : ℝ, g x ∂(gaussianReal 0 1) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x =
      c * Real.exp (-(1/2 : ℝ) * x^2) := by
    intro x
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    congr 1
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have hleft : (∫ x : ℝ, gaussianPDFReal 0 1 x • (x * f x)) =
      c * ∫ x : ℝ, x * f x * Real.exp (-(1/2 : ℝ) * x^2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [hpdf, smul_eq_mul]
    ring
  have hright : (∫ x : ℝ, gaussianPDFReal 0 1 x • g x) =
      c * ∫ x : ℝ, g x * Real.exp (-(1/2 : ℝ) * x^2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [hpdf, smul_eq_mul]
    ring
  rw [hleft, hright, gaussian_weight_integration_by_parts f g C D hd hg hf hgb]

end Bennett

#print axioms Bennett.standard_gaussian_integration_by_parts


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The exact coordinate derivative of the Gibbs weight is uniformly
bounded, independently of the intercept and the Gaussian coordinate. -/
theorem affine_softmax_weight_derivative_bound {I : Type*}
    [Fintype I] [Nonempty I] (β : ℝ) (a b : I → ℝ) (k : I) (t : ℝ) :
    |β * softmaxWeight β (fun i => a i * t + b i) k *
      (a k - ∑ i, softmaxWeight β (fun j => a j * t + b j) i * a i)| ≤
      |β| * (|a k| + ∑ i, |a i|) := by
  let x : I → ℝ := fun i => a i * t + b i
  have hdiff : |a k - ∑ i, softmaxWeight β x i * a i| ≤
      |a k| + ∑ i, |a i| :=
    (abs_sub _ _).trans (add_le_add_left (softmax_velocity_bound β x a) _)
  have hw := softmax_weight_le_one β x k
  have hw0 := softmax_weight_nonneg β x k
  change |β * softmaxWeight β x k *
      (a k - ∑ i, softmaxWeight β x i * a i)| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hw0]
  calc
    _ ≤ (|β| * 1) * |a k - ∑ i, softmaxWeight β x i * a i| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (abs_nonneg β)) (abs_nonneg _)
    _ = |β| * |a k - ∑ i, softmaxWeight β x i * a i| := by rw [mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (abs_nonneg β)

/-- Gaussian integration by parts specialized to the affine coordinate
slices of the Gibbs weights in the interpolation argument. -/
theorem gaussian_affine_softmax_ibp {I : Type*}
    [Fintype I] [Nonempty I] (β : ℝ) (a b : I → ℝ) (k : I) :
    (∫ t : ℝ, t * softmaxWeight β (fun i => a i * t + b i) k
      ∂(gaussianReal 0 1)) =
    ∫ t : ℝ, β * softmaxWeight β (fun i => a i * t + b i) k *
      (a k - ∑ i, softmaxWeight β (fun j => a j * t + b j) i * a i)
      ∂(gaussianReal 0 1) := by
  apply standard_gaussian_integration_by_parts _ _ 1
    (|β| * (|a k| + ∑ i, |a i|))
  · intro t
    apply softmax_weight_hasDerivAt β t (fun i z => a i * z + b i) a
    intro i
    simpa using ((hasDerivAt_id t).const_mul (a i)).add_const (b i)
  · unfold softmaxWeight
    fun_prop
  · intro t
    rw [abs_of_nonneg (softmax_weight_nonneg _ _ _)]
    exact softmax_weight_le_one _ _ _
  · intro t
    exact affine_softmax_weight_derivative_bound β a b k t

#print axioms affine_softmax_weight_derivative_bound
#print axioms gaussian_affine_softmax_ibp
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Coordinate integration by parts on a product probability space.
The second coordinate is Gaussian, and the first coordinate contains
all other random variables. The two joint integrability hypotheses
are discharged separately by the bounds on the Gibbs weights. -/
theorem gaussian_affine_softmax_product_ibp {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : ℝ) (a : I → ℝ) (b : Ω → I → ℝ) (k : I)
    (hleft : Integrable (fun z : Ω × ℝ =>
      z.2 * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k)
      (μ.prod (gaussianReal 0 1)))
    (hright : Integrable (fun z : Ω × ℝ =>
      β * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k *
        (a k - ∑ i, softmaxWeight β (fun j => a j * z.2 + b z.1 j) i * a i))
      (μ.prod (gaussianReal 0 1))) :
    (∫ z : Ω × ℝ,
      z.2 * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k
      ∂(μ.prod (gaussianReal 0 1))) =
    ∫ z : Ω × ℝ,
      β * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k *
        (a k - ∑ i, softmaxWeight β (fun j => a j * z.2 + b z.1 j) i * a i)
      ∂(μ.prod (gaussianReal 0 1)) := by
  rw [integral_prod _ hleft, integral_prod _ hright]
  apply integral_congr_ae
  filter_upwards with ω
  exact gaussian_affine_softmax_ibp β a (b ω) k

/-- Joint integrability of the bounded coordinate derivative in the
preceding product formula, for measurable intercepts. -/
theorem gaussian_affine_softmax_product_derivative_integrable {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : ℝ) (a : I → ℝ) (b : Ω → I → ℝ) (k : I)
    (hb : ∀ i, Measurable (fun ω => b ω i)) :
    Integrable (fun z : Ω × ℝ =>
      β * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k *
        (a k - ∑ i, softmaxWeight β (fun j => a j * z.2 + b z.1 j) i * a i))
      (μ.prod (gaussianReal 0 1)) := by
  have hm : ∀ i, Measurable (fun z : Ω × ℝ => a i * z.2 + b z.1 i) :=
    fun i => (measurable_const.mul measurable_snd).add ((hb i).comp measurable_fst)
  have hg : ∀ i, Measurable (fun z : Ω × ℝ =>
      softmaxWeight β (fun j => a j * z.2 + b z.1 j) i) := by
    intro i
    unfold softmaxWeight
    fun_prop
  have hf : Measurable (fun z : Ω × ℝ =>
      β * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k *
        (a k - ∑ i, softmaxWeight β (fun j => a j * z.2 + b z.1 j) i * a i)) := by
    fun_prop
  have hC : Integrable (fun _ : Ω × ℝ => |β| * (|a k| + ∑ i, |a i|))
      (μ.prod (gaussianReal 0 1)) := integrable_const _
  apply hC.mono' hf.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact affine_softmax_weight_derivative_bound β a (b z.1) k z.2

#print axioms gaussian_affine_softmax_product_ibp
#print axioms gaussian_affine_softmax_product_derivative_integrable
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The remaining joint integrability condition follows from the
Gaussian second marginal and the bound of one on each Gibbs weight. -/
theorem gaussian_affine_softmax_product_left_integrable {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : ℝ) (a : I → ℝ) (b : Ω → I → ℝ) (k : I)
    (hb : ∀ i, Measurable (fun ω => b ω i)) :
    Integrable (fun z : Ω × ℝ =>
      z.2 * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k)
      (μ.prod (gaussianReal 0 1)) := by
  have hs : Measure.map (Prod.snd : Ω × ℝ → ℝ)
      (μ.prod (gaussianReal 0 1)) = gaussianReal 0 1 := by
    rw [Measure.map_snd_prod]
    simp
  have hi : Integrable (Prod.snd : Ω × ℝ → ℝ)
      (μ.prod (gaussianReal 0 1)) := by
    simpa using gaussian_power_integrable
      (μ.prod (gaussianReal 0 1)) Prod.snd hs 1
  have hm : ∀ i, Measurable (fun z : Ω × ℝ => a i * z.2 + b z.1 i) :=
    fun i => (measurable_const.mul measurable_snd).add ((hb i).comp measurable_fst)
  have hg : Measurable (fun z : Ω × ℝ =>
      softmaxWeight β (fun j => a j * z.2 + b z.1 j) k) := by
    unfold softmaxWeight
    fun_prop
  apply hi.norm.mono' (measurable_snd.mul hg).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_weight_nonneg _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (softmax_weight_le_one _ _ _)

/-- Coordinate integration by parts with both joint integrability
conditions proved, not assumed. -/
theorem gaussian_affine_softmax_product_ibp_measurable {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : ℝ) (a : I → ℝ) (b : Ω → I → ℝ) (k : I)
    (hb : ∀ i, Measurable (fun ω => b ω i)) :
    (∫ z : Ω × ℝ,
      z.2 * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k
      ∂(μ.prod (gaussianReal 0 1))) =
    ∫ z : Ω × ℝ,
      β * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k *
        (a k - ∑ i, softmaxWeight β (fun j => a j * z.2 + b z.1 j) i * a i)
      ∂(μ.prod (gaussianReal 0 1)) := by
  exact gaussian_affine_softmax_product_ibp μ β a b k
    (gaussian_affine_softmax_product_left_integrable μ β a b k hb)
    (gaussian_affine_softmax_product_derivative_integrable μ β a b k hb)

#print axioms gaussian_affine_softmax_product_left_integrable
#print axioms gaussian_affine_softmax_product_ibp_measurable
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Separate any one coordinate of the finite Gaussian product.
The coordinate is placed second to match the Fubini IBP theorem. -/
noncomputable def gaussianCoordinateSplit (n : ℕ) (j : Fin (n+1)) :
    (Fin (n+1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).trans
    (MeasurableEquiv.prodComm)

theorem gaussian_coordinate_split_preserving (n : ℕ) (j : Fin (n+1)) :
    MeasurePreserving (gaussianCoordinateSplit n j)
      (gaussianProduct (Fin (n+1)))
      ((gaussianProduct (Fin n)).prod (gaussianReal 0 1)) := by
  have h := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => gaussianReal 0 1) j
  have hs : MeasurePreserving
      (Prod.swap : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ)
      ((gaussianReal 0 1).prod (gaussianProduct (Fin n)))
      ((gaussianProduct (Fin n)).prod (gaussianReal 0 1)) :=
    Measure.measurePreserving_swap
  exact hs.comp h

theorem gaussian_coordinate_split_apply (n : ℕ) (j : Fin (n+1))
    (ω : Fin (n+1) → ℝ) :
    gaussianCoordinateSplit n j ω = (fun l : Fin n => ω (j.succAbove l), ω j) := by
  rfl

/-- Explicit decomposition of a Gaussian linear form into the chosen
coordinate and an intercept depending only on the other coordinates. -/
theorem gaussian_linear_form_split {I : Type*} (n : ℕ)
    (A : I → Fin (n+1) → ℝ) (j : Fin (n+1))
    (ω : Fin (n+1) → ℝ) (i : I) :
    (∑ l, A i l * ω l) =
      A i j * (gaussianCoordinateSplit n j ω).2 +
        ∑ l : Fin n, A i (j.succAbove l) * (gaussianCoordinateSplit n j ω).1 l := by
  rw [gaussian_coordinate_split_apply]
  exact Fin.sum_univ_succAbove (fun l => A i l * ω l) j

/-- The coordinate Gaussian IBP identity for the actual finite product
and arbitrary linear forms, with no extra integrability hypotheses. -/
theorem gaussian_linear_softmax_coordinate_ibp {I : Type*}
    [Fintype I] [Nonempty I] (n : ℕ)
    (β : ℝ) (A : I → Fin (n+1) → ℝ) (k : I) (j : Fin (n+1)) :
    (∫ ω : Fin (n+1) → ℝ,
      ω j * softmaxWeight β (fun i => ∑ l, A i l * ω l) k
      ∂(gaussianProduct (Fin (n+1)))) =
    ∫ ω : Fin (n+1) → ℝ,
      β * softmaxWeight β (fun i => ∑ l, A i l * ω l) k *
        (A k j - ∑ i, softmaxWeight β (fun u => ∑ l, A u l * ω l) i * A i j)
      ∂(gaussianProduct (Fin (n+1))) := by
  let a : I → ℝ := fun i => A i j
  let b : (Fin n → ℝ) → I → ℝ :=
    fun z i => ∑ l : Fin n, A i (j.succAbove l) * z l
  let e := gaussianCoordinateSplit n j
  have he := gaussian_coordinate_split_preserving n j
  have hb : ∀ i, Measurable (fun z => b z i) := by
    intro i
    dsimp [b]
    fun_prop
  let L : (Fin n → ℝ) × ℝ → ℝ := fun z =>
    z.2 * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k
  let R : (Fin n → ℝ) × ℝ → ℝ := fun z =>
    β * softmaxWeight β (fun i => a i * z.2 + b z.1 i) k *
      (a k - ∑ i, softmaxWeight β (fun u => a u * z.2 + b z.1 u) i * a i)
  have hforms (ω : Fin (n+1) → ℝ) :
      (fun i => a i * (e ω).2 + b (e ω).1 i) =
      (fun i => ∑ l, A i l * ω l) := by
    funext i
    exact (gaussian_linear_form_split n A j ω i).symm
  have hcoord (ω : Fin (n+1) → ℝ) : (e ω).2 = ω j := by
    rfl
  calc
    _ = ∫ ω : Fin (n+1) → ℝ, L (e ω) ∂(gaussianProduct (Fin (n+1))) := by
      apply integral_congr_ae
      filter_upwards with ω
      dsimp only [L]
      rw [hforms, hcoord]
    _ = ∫ z, L z ∂((gaussianProduct (Fin n)).prod (gaussianReal 0 1)) :=
      he.integral_comp' L
    _ = ∫ z, R z ∂((gaussianProduct (Fin n)).prod (gaussianReal 0 1)) :=
      gaussian_affine_softmax_product_ibp_measurable (gaussianProduct (Fin n))
        β a b k hb
    _ = ∫ ω : Fin (n+1) → ℝ, R (e ω) ∂(gaussianProduct (Fin (n+1))) :=
      (he.integral_comp' R).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      dsimp only [R]
      rw [hforms]

#print axioms gaussian_coordinate_split_preserving
#print axioms gaussian_coordinate_split_apply
#print axioms gaussian_linear_form_split
#print axioms gaussian_linear_softmax_coordinate_ibp
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Gibbs weight of a finite linear Gaussian process. -/
noncomputable def linearGibbs {I J : Type*} [Fintype I] [Fintype J]
    (β : ℝ) (A : I → J → ℝ) (ω : J → ℝ) (i : I) : ℝ :=
  softmaxWeight β (fun k => ∑ j, A k j * ω j) i

/-- The coordinate term in Gaussian integration by parts is integrable
because the Gibbs weight is bounded by one. -/
theorem linear_gibbs_coordinate_integrable {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J]
    (β : ℝ) (A : I → J → ℝ) (i : I) (j : J) :
    Integrable (fun ω : J → ℝ => ω j * linearGibbs β A ω i)
      (gaussianProduct J) := by
  have h : Integrable (fun ω : J → ℝ => ω j) (gaussianProduct J) := by
    simpa using gaussian_power_integrable (gaussianProduct J)
      (fun ω : J → ℝ => ω j) (gaussian_product_coordinate_law j) 1
  have hm : Measurable (fun ω : J → ℝ => ω j * linearGibbs β A ω i) := by
    unfold linearGibbs softmaxWeight
    fun_prop
  apply h.norm.mono' hm.aestronglyMeasurable
  filter_upwards with ω
  change ‖ω j * softmaxWeight β (fun k => ∑ l, A k l * ω l) i‖ ≤ ‖ω j‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (softmax_weight_nonneg _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (softmax_weight_le_one _ _ _)

/-- The derivative term in Gaussian integration by parts is integrable
by the uniform bound already proved for affine Gibbs weights. -/
theorem linear_gibbs_derivative_integrable {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J]
    (β : ℝ) (A : I → J → ℝ) (i : I) (j : J) :
    Integrable (fun ω : J → ℝ => β * linearGibbs β A ω i *
      (A i j - ∑ k, linearGibbs β A ω k * A k j))
      (gaussianProduct J) := by
  have hm : Measurable (fun ω : J → ℝ => β * linearGibbs β A ω i *
      (A i j - ∑ k, linearGibbs β A ω k * A k j)) := by
    unfold linearGibbs softmaxWeight
    fun_prop
  have hC : Integrable
      (fun _ : J → ℝ => |β| * (|A i j| + ∑ k, |A k j|))
      (gaussianProduct J) := integrable_const _
  apply hC.mono' hm.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  have h := affine_softmax_weight_derivative_bound β
    (fun k => A k j) (fun k => ∑ l, A k l * ω l) i 0
  simpa [linearGibbs] using h

/-- Sum the coordinate Gaussian integration-by-parts identities against
arbitrary velocity coefficients. This is the integrated velocity formula
before rewriting its right-hand side as a covariance contraction. -/
theorem gaussian_linear_velocity_ibp {I : Type*}
    [Fintype I] [Nonempty I] (n : ℕ)
    (β : ℝ) (A C : I → Fin (n+1) → ℝ) :
    (∫ ω : Fin (n+1) → ℝ, ∑ i, ∑ j,
      C i j * (ω j * linearGibbs β A ω i) ∂(gaussianProduct (Fin (n+1)))) =
    ∫ ω : Fin (n+1) → ℝ, ∑ i, ∑ j,
      C i j * (β * linearGibbs β A ω i *
        (A i j - ∑ k, linearGibbs β A ω k * A k j))
      ∂(gaussianProduct (Fin (n+1))) := by
  classical
  have hl : ∀ i j, Integrable (fun ω : Fin (n+1) → ℝ =>
      C i j * (ω j * linearGibbs β A ω i)) (gaussianProduct (Fin (n+1))) :=
    fun i j => (linear_gibbs_coordinate_integrable β A i j).const_mul (C i j)
  have hr : ∀ i j, Integrable (fun ω : Fin (n+1) → ℝ =>
      C i j * (β * linearGibbs β A ω i *
        (A i j - ∑ k, linearGibbs β A ω k * A k j)))
        (gaussianProduct (Fin (n+1))) :=
    fun i j => (linear_gibbs_derivative_integrable β A i j).const_mul (C i j)
  rw [integral_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ (fun j _ => hl i j)),
    integral_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ (fun j _ => hr i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum Finset.univ (fun j _ => hl i j),
    integral_finset_sum Finset.univ (fun j _ => hr i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_const_mul]
  congr 1
  exact gaussian_linear_softmax_coordinate_ibp n β A i j

#print axioms linear_gibbs_coordinate_integrable
#print axioms linear_gibbs_derivative_integrable
#print axioms gaussian_linear_velocity_ibp
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- Mixed Gram matrix of the coefficient velocity and the coefficients. -/
def mixedGram {I J : Type*} [Fintype J] (C A : I → J → ℝ) (i k : I) : ℝ :=
  ∑ j, C i j * A k j

/-- The finite algebra needed to turn the Gaussian IBP expression
into the covariance contraction. No probabilistic assumptions. -/
theorem gaussian_velocity_gram_identity {I J : Type*}
    [Fintype I] [Fintype J] (β : ℝ) (p : I → ℝ) (A C : I → J → ℝ) :
    (∑ i, ∑ j, C i j * (β * p i *
      (A i j - ∑ k, p k * A k j))) =
    β * ((∑ i, p i * mixedGram C A i i) -
      ∑ i, ∑ k, p i * p k * mixedGram C A i k) := by
  classical
  have hrow (i : I) : (∑ j, C i j * (β * p i *
      (A i j - ∑ k, p k * A k j))) =
      β * (p i * mixedGram C A i i -
        ∑ k, p i * p k * mixedGram C A i k) := by
    calc
      _ = β * (∑ j, (p i * (C i j * A i j) -
          ∑ k, (p i * p k) * (C i j * A k j))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have he : (∑ k, (p i * p k) * (C i j * A k j)) =
            (p i * C i j) * ∑ k, p k * A k j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [he]
        ring
      _ = β * ((∑ j, p i * (C i j * A i j)) -
          ∑ j, ∑ k, (p i * p k) * (C i j * A k j)) := by
        rw [Finset.sum_sub_distrib]
      _ = _ := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset J))
          (t := (Finset.univ : Finset I))]
        simp only [mixedGram, Finset.mul_sum]
  calc
    _ = ∑ i, β * (p i * mixedGram C A i i -
        ∑ k, p i * p k * mixedGram C A i k) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hrow i
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Integrated velocity written directly as a mixed Gram contraction,
using the actual Gaussian measure rather than an assumed identity. -/
theorem gaussian_linear_velocity_gram {I : Type*}
    [Fintype I] [Nonempty I] (n : ℕ)
    (β : ℝ) (A C : I → Fin (n+1) → ℝ) :
    (∫ ω : Fin (n+1) → ℝ, ∑ i, ∑ j,
      C i j * (ω j * linearGibbs β A ω i) ∂(gaussianProduct (Fin (n+1)))) =
    β * ∫ ω : Fin (n+1) → ℝ,
      ((∑ i, linearGibbs β A ω i * mixedGram C A i i) -
        ∑ i, ∑ k, linearGibbs β A ω i * linearGibbs β A ω k *
          mixedGram C A i k) ∂(gaussianProduct (Fin (n+1))) := by
  rw [gaussian_linear_velocity_ibp n β A C, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  exact gaussian_velocity_gram_identity β (linearGibbs β A ω) A C

#print axioms gaussian_velocity_gram_identity
#print axioms gaussian_linear_velocity_gram
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- An integrable envelope for the smooth maximum of linear Gaussian
forms, including the deterministic logarithmic approximation error. -/
theorem gaussian_linear_smooth_maximum_integrable {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J]
    (β : ℝ) (hβ : 0 < β) (A : I → J → ℝ) :
    Integrable (fun ω : J → ℝ => smoothMaximum β
      (fun i => ∑ j, A i j * ω j)) (gaussianProduct J) := by
  classical
  let x : (J → ℝ) → I → ℝ := fun ω i => ∑ j, A i j * ω j
  have hx (i : I) : Integrable (fun ω => x ω i) (gaussianProduct J) := by
    apply integrable_finset_sum Finset.univ
    intro j _
    have hj : Integrable (fun ω : J → ℝ => ω j) (gaussianProduct J) := by
      simpa using gaussian_power_integrable (gaussianProduct J)
        (fun ω : J → ℝ => ω j) (gaussian_product_coordinate_law j) 1
    exact hj.const_mul (A i j)
  have hm : Measurable (fun ω : J → ℝ => smoothMaximum β (x ω)) := by
    unfold smoothMaximum
    dsimp [x]
    fun_prop
  have hi : Integrable (fun ω => (∑ i, ‖x ω i‖) +
      Real.log (Fintype.card I : ℝ)/β) (gaussianProduct J) :=
    (integrable_finset_sum Finset.univ (fun i _ => (hx i).norm)).add
      (integrable_const _)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with ω
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (x ω)
    Finset.univ_nonempty
  have hb := smooth_maximum_bounds β hβ (x ω) k (fun i => hk i (Finset.mem_univ i))
  have hc : (1 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hC : 0 ≤ Real.log (Fintype.card I : ℝ)/β :=
    div_nonneg (Real.log_nonneg hc) hβ.le
  have hsum : |x ω k| ≤ ∑ i, ‖x ω i‖ := by
    rw [← Real.norm_eq_abs]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (x ω i)) (Finset.mem_univ k)
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (x ω k), hb.1]
  · linarith [le_abs_self (x ω k), hb.2]

/-- Differentiate the integrated smooth maximum of a curve of Gaussian
linear forms, assuming only a local uniform bound on the coefficient
velocities. The integrable domination is constructed from Gaussian
first moments; the derivative under the integral is not assumed. -/
theorem gaussian_linear_smooth_maximum_hasDerivAt {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J]
    (β t δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ)
    (A C : ℝ → I → J → ℝ) (K : I → J → ℝ)
    (hK : ∀ s ∈ Metric.ball t δ, ∀ i j, |C s i j| ≤ K i j)
    (hd : ∀ s ∈ Metric.ball t δ, ∀ i j,
      HasDerivAt (fun u => A u i j) (C s i j) s) :
    HasDerivAt (fun s => ∫ ω : J → ℝ,
      smoothMaximum β (fun i => ∑ j, A s i j * ω j) ∂(gaussianProduct J))
      (∫ ω : J → ℝ, ∑ i, ∑ j, C t i j *
        (ω j * linearGibbs β (A t) ω i) ∂(gaussianProduct J)) t := by
  classical
  let F : ℝ → (J → ℝ) → ℝ := fun s ω =>
    smoothMaximum β (fun i => ∑ j, A s i j * ω j)
  let V : ℝ → (J → ℝ) → ℝ := fun s ω =>
    ∑ i, linearGibbs β (A s) ω i * ∑ j, C s i j * ω j
  let B : (J → ℝ) → ℝ := fun ω => ∑ i, ∑ j, K i j * |ω j|
  have hBi : Integrable B (gaussianProduct J) := by
    apply integrable_finset_sum Finset.univ
    intro i _
    apply integrable_finset_sum Finset.univ
    intro j _
    have hj : Integrable (fun ω : J → ℝ => ω j) (gaussianProduct J) := by
      simpa using gaussian_power_integrable (gaussianProduct J)
        (fun ω : J → ℝ => ω j) (gaussian_product_coordinate_law j) 1
    simpa only [Real.norm_eq_abs] using hj.norm.const_mul (K i j)
  have hFm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (gaussianProduct J) :=
    Filter.Eventually.of_forall fun s =>
      (gaussian_linear_smooth_maximum_integrable β hβ (A s)).aestronglyMeasurable
  have hVm : AEStronglyMeasurable (V t) (gaussianProduct J) := by
    apply Measurable.aestronglyMeasurable
    dsimp [V, linearGibbs, softmaxWeight]
    fun_prop
  have hbound : ∀ᵐ ω ∂(gaussianProduct J),
      ∀ s ∈ Metric.ball t δ, ‖V s ω‖ ≤ B ω := by
    filter_upwards with ω s hs
    rw [Real.norm_eq_abs]
    apply (softmax_velocity_bound β
      (fun i => ∑ j, A s i j * ω j) (fun i => ∑ j, C s i j * ω j)).trans
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hK s hs i j) (abs_nonneg _)
  have hdiff : ∀ᵐ ω ∂(gaussianProduct J),
      ∀ s ∈ Metric.ball t δ, HasDerivAt (fun u => F u ω) (V s ω) s := by
    filter_upwards with ω s hs
    apply smooth_maximum_hasDerivAt β s hβ
    intro i
    apply HasDerivAt.sum
    intro j _
    exact (hd s hs i j).mul_const (ω j)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hδ hFm
    (gaussian_linear_smooth_maximum_integrable β hβ (A t))
    hVm hbound hBi hdiff).2
  have he : (∫ ω, V t ω ∂(gaussianProduct J)) =
      ∫ ω : J → ℝ, ∑ i, ∑ j, C t i j *
        (ω j * linearGibbs β (A t) ω i) ∂(gaussianProduct J) := by
    apply integral_congr_ae
    filter_upwards with ω
    dsimp only [V]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at h
  exact h

#print axioms gaussian_linear_smooth_maximum_integrable
#print axioms gaussian_linear_smooth_maximum_hasDerivAt
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- Trigonometric interpolation avoids singular derivatives at the
endpoints of the usual square-root interpolation. -/
noncomputable def gaussianInterp {I J : Type*}
    (A B : I → J → ℝ) (t : ℝ) (i : I) (j : J) : ℝ :=
  Real.cos t * A i j + Real.sin t * B i j

noncomputable def gaussianInterpVelocity {I J : Type*}
    (A B : I → J → ℝ) (t : ℝ) (i : I) (j : J) : ℝ :=
  -Real.sin t * A i j + Real.cos t * B i j

theorem gaussian_interp_coeff_derivative {I J : Type*}
    (A B : I → J → ℝ) (t : ℝ) (i : I) (j : J) :
    HasDerivAt (fun u => gaussianInterp A B u i j)
      (gaussianInterpVelocity A B t i j) t := by
  exact ((Real.hasDerivAt_cos t).mul_const (A i j)).add
    ((Real.hasDerivAt_sin t).mul_const (B i j))

theorem gaussian_interp_velocity_bound {I J : Type*}
    (A B : I → J → ℝ) (t : ℝ) (i : I) (j : J) :
    |gaussianInterpVelocity A B t i j| ≤ |A i j| + |B i j| := by
  unfold gaussianInterpVelocity
  calc
    _ ≤ |-Real.sin t * A i j| + |Real.cos t * B i j| := abs_add_le _ _
    _ = |Real.sin t| * |A i j| + |Real.cos t| * |B i j| := by
      rw [abs_mul, abs_mul, abs_neg]
    _ ≤ _ := add_le_add
      (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩))

/-- The mixed Gram matrix of the trigonometric interpolation is exactly
the difference of the two Gram matrices times sin(t)cos(t), when the
two coefficient arrays are supported on disjoint coordinates. -/
theorem gaussian_interp_gram {I J : Type*} [Fintype J]
    (A B : I → J → ℝ) (horth : ∀ i k j, A i j * B k j = 0)
    (t : ℝ) (i k : I) :
    mixedGram (gaussianInterpVelocity A B t) (gaussianInterp A B t) i k =
      (Real.sin t * Real.cos t) * (mixedGram B B i k - mixedGram A A i k) := by
  unfold mixedGram
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold gaussianInterpVelocity gaussianInterp
  have h1 := horth i k j
  have h2 : B i j * A k j = 0 := by rw [mul_comm, horth]
  calc
    _ = -(Real.sin t * Real.cos t) * (A i j * A k j) -
        Real.sin t ^ 2 * (A i j * B k j) +
        Real.cos t ^ 2 * (B i j * A k j) +
        (Real.sin t * Real.cos t) * (B i j * B k j) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- Specialization of dominated differentiation to the actual
interpolation curve; the local derivative bounds are now explicit. -/
theorem gaussian_interp_integral_hasDerivAt {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J]
    (β t : ℝ) (hβ : 0 < β) (A B : I → J → ℝ) :
    HasDerivAt (fun s => ∫ ω : J → ℝ, smoothMaximum β
      (fun i => ∑ j, gaussianInterp A B s i j * ω j) ∂(gaussianProduct J))
      (∫ ω : J → ℝ, ∑ i, ∑ j, gaussianInterpVelocity A B t i j *
        (ω j * linearGibbs β (gaussianInterp A B t) ω i) ∂(gaussianProduct J)) t := by
  apply gaussian_linear_smooth_maximum_hasDerivAt β t 1 hβ (by norm_num)
    (gaussianInterp A B) (gaussianInterpVelocity A B)
    (fun i j => |A i j| + |B i j|)
  · intro s _ i j
    exact gaussian_interp_velocity_bound A B s i j
  · intro s _ i j
    exact gaussian_interp_coeff_derivative A B s i j

#print axioms gaussian_interp_coeff_derivative
#print axioms gaussian_interp_velocity_bound
#print axioms gaussian_interp_gram
#print axioms gaussian_interp_integral_hasDerivAt
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- The smooth Gaussian interpolation is monotone whenever the
squared increment ordering holds in Gram-matrix form. -/
theorem gaussian_interp_derivative_nonneg {I : Type*}
    [Fintype I] [Nonempty I] (n : ℕ)
    (β t : ℝ) (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi/2)
    (A B : I → Fin (n+1) → ℝ)
    (horth : ∀ i k j, A i j * B k j = 0)
    (hD : ∀ i k,
      0 ≤ (mixedGram B B i i - mixedGram A A i i) +
        (mixedGram B B k k - mixedGram A A k k) -
        2 * (mixedGram B B i k - mixedGram A A i k)) :
    0 ≤ deriv (fun s => ∫ ω : Fin (n+1) → ℝ,
      smoothMaximum β (fun i => ∑ j, gaussianInterp A B s i j * ω j)
      ∂(gaussianProduct (Fin (n+1)))) t := by
  rw [(gaussian_interp_integral_hasDerivAt β t hβ A B).deriv,
    gaussian_linear_velocity_gram]
  apply mul_nonneg hβ.le
  apply integral_nonneg
  intro ω
  let D : I → I → ℝ :=
    mixedGram (gaussianInterpVelocity A B t) (gaussianInterp A B t)
  have hsc : 0 ≤ Real.sin t * Real.cos t := by
    apply mul_nonneg
    · exact Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
    · exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) ht1
  have hinc (i k : I) : 0 ≤ D i i + D k k - 2 * D i k := by
    dsimp only [D]
    rw [gaussian_interp_gram A B horth t i i,
      gaussian_interp_gram A B horth t k k,
      gaussian_interp_gram A B horth t i k]
    have hh := mul_nonneg hsc (hD i k)
    nlinarith only [hh]
  exact softmax_covariance_contraction_nonneg β
    (fun i => ∑ j, gaussianInterp A B t i j * ω j) D hinc

/-- Integrated smooth maximum comparison, without assuming an
interpolation derivative or a Gaussian comparison theorem. -/
theorem gaussian_linear_smooth_comparison {I : Type*}
    [Fintype I] [Nonempty I] (n : ℕ)
    (β : ℝ) (hβ : 0 < β)
    (A B : I → Fin (n+1) → ℝ)
    (horth : ∀ i k j, A i j * B k j = 0)
    (hD : ∀ i k,
      0 ≤ (mixedGram B B i i - mixedGram A A i i) +
        (mixedGram B B k k - mixedGram A A k k) -
        2 * (mixedGram B B i k - mixedGram A A i k)) :
    (∫ ω : Fin (n+1) → ℝ, smoothMaximum β
      (fun i => ∑ j, A i j * ω j) ∂(gaussianProduct (Fin (n+1)))) ≤
    ∫ ω : Fin (n+1) → ℝ, smoothMaximum β
      (fun i => ∑ j, B i j * ω j) ∂(gaussianProduct (Fin (n+1))) := by
  let F : ℝ → ℝ := fun s => ∫ ω : Fin (n+1) → ℝ,
    smoothMaximum β (fun i => ∑ j, gaussianInterp A B s i j * ω j)
    ∂(gaussianProduct (Fin (n+1)))
  have hd : Differentiable ℝ F :=
    fun t => (gaussian_interp_integral_hasDerivAt β t hβ A B).differentiableAt
  have hm : MonotoneOn F (Set.Icc 0 (Real.pi/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn
      hd.differentiableOn
    intro t ht
    have ht' : t ∈ Set.Icc 0 (Real.pi/2) := interior_subset ht
    exact gaussian_interp_derivative_nonneg n β t hβ ht'.1 ht'.2 A B horth hD
  have hp : 0 ≤ Real.pi/2 := by positivity
  have h := hm (show (0 : ℝ) ∈ Set.Icc 0 (Real.pi/2) from ⟨le_rfl, hp⟩)
    (show Real.pi/2 ∈ Set.Icc 0 (Real.pi/2) from ⟨hp, le_rfl⟩) hp
  simpa [F, gaussianInterp, Real.sin_zero, Real.cos_zero,
    Real.sin_pi_div_two, Real.cos_pi_div_two] using h

#print axioms gaussian_interp_derivative_nonneg
#print axioms gaussian_linear_smooth_comparison
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- Integrability of any measurable attained selector of finite linear
Gaussian forms, without requiring their variances to be equal. -/
theorem gaussian_linear_selector_integrable {I J : Type*}
    [Fintype I] [Fintype J] (A : I → J → ℝ)
    (M : (J → ℝ) → ℝ)
    (hm : AEStronglyMeasurable M (gaussianProduct J))
    (hatt : ∀ ω, ∃ i, M ω = ∑ j, A i j * ω j) :
    Integrable M (gaussianProduct J) := by
  classical
  have hx (i : I) : Integrable (fun ω : J → ℝ => ∑ j, A i j * ω j)
      (gaussianProduct J) := by
    apply integrable_finset_sum Finset.univ
    intro j _
    have hj : Integrable (fun ω : J → ℝ => ω j) (gaussianProduct J) := by
      simpa using gaussian_power_integrable (gaussianProduct J)
        (fun ω : J → ℝ => ω j) (gaussian_product_coordinate_law j) 1
    exact hj.const_mul (A i j)
  have hsum : Integrable (fun ω : J → ℝ => ∑ i, ‖∑ j, A i j * ω j‖)
      (gaussianProduct J) :=
    integrable_finset_sum Finset.univ (fun i _ => (hx i).norm)
  apply hsum.mono' hm
  filter_upwards with ω
  obtain ⟨i, hi⟩ := hatt ω
  rw [hi]
  exact Finset.single_le_sum (fun k _ => norm_nonneg (∑ j, A k j * ω j))
    (Finset.mem_univ i)

/-- Finite Gaussian maximum comparison for disjoint-coordinate linear
processes, with arbitrary measurable attained maxima and with no
assumed Gaussian comparison or interpolation formula. -/
theorem gaussian_linear_maximum_comparison {I : Type*}
    [Fintype I] [Nonempty I] (n : ℕ)
    (A B : I → Fin (n+1) → ℝ)
    (horth : ∀ i k j, A i j * B k j = 0)
    (hD : ∀ i k,
      0 ≤ (mixedGram B B i i - mixedGram A A i i) +
        (mixedGram B B k k - mixedGram A A k k) -
        2 * (mixedGram B B i k - mixedGram A A i k))
    (M N : (Fin (n+1) → ℝ) → ℝ)
    (hm : AEStronglyMeasurable M (gaussianProduct (Fin (n+1))))
    (hn : AEStronglyMeasurable N (gaussianProduct (Fin (n+1))))
    (hM : ∀ ω, ∃ k : I, M ω = (∑ j, A k j * ω j) ∧
      ∀ i, (∑ j, A i j * ω j) ≤ ∑ j, A k j * ω j)
    (hN : ∀ ω, ∃ k : I, N ω = (∑ j, B k j * ω j) ∧
      ∀ i, (∑ j, B i j * ω j) ≤ ∑ j, B k j * ω j) :
    (∫ ω, M ω ∂(gaussianProduct (Fin (n+1)))) ≤
      ∫ ω, N ω ∂(gaussianProduct (Fin (n+1))) := by
  apply integrated_softmax_comparison (gaussianProduct (Fin (n+1)))
    (fun i ω => ∑ j, A i j * ω j) (fun i ω => ∑ j, B i j * ω j) M N
  · exact gaussian_linear_selector_integrable A M hm
      (fun ω => ⟨(hM ω).choose, (hM ω).choose_spec.1⟩)
  · exact gaussian_linear_selector_integrable B N hn
      (fun ω => ⟨(hN ω).choose, (hN ω).choose_spec.1⟩)
  · exact hM
  · exact hN
  · intro β hβ
    exact gaussian_linear_smooth_maximum_integrable β hβ A
  · intro β hβ
    exact gaussian_linear_smooth_maximum_integrable β hβ B
  · intro β hβ
    exact gaussian_linear_smooth_comparison n β hβ A B horth hD

#print axioms gaussian_linear_selector_integrable
#print axioms gaussian_linear_maximum_comparison
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- A change of the finite Gaussian coordinate index preserves the law. -/
theorem gaussian_product_reindex {J J' : Type*} [Fintype J] [Fintype J']
    (e : J' ≃ J) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e)
      (gaussianProduct J') (gaussianProduct J) := by
  exact measurePreserving_piCongrLeft (fun _ : J => gaussianReal 0 1) e

/-- Relabeling coordinates leaves every integrated functional of a
finite family of Gaussian linear forms unchanged. -/
theorem gaussian_linear_reindex_integral {I J J' : Type*}
    [Fintype J] [Fintype J'] (e : J' ≃ J) (A : I → J → ℝ)
    (F : (I → ℝ) → ℝ) :
    (∫ ω : J' → ℝ, F (fun i => ∑ j, A i (e j) * ω j)
      ∂(gaussianProduct J')) =
    ∫ ω : J → ℝ, F (fun i => ∑ j, A i j * ω j)
      ∂(gaussianProduct J) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e
  calc
    _ = ∫ ω : J' → ℝ, F (fun i => ∑ j, A i j * (E ω) j)
        ∂(gaussianProduct J') := by
      apply integral_congr_ae
      filter_upwards with ω
      congr 1
      funext i
      calc
        _ = ∑ j : J', A i (e j) * (E ω) (e j) := by
          apply Finset.sum_congr rfl
          intro j _
          have h : (E ω) (e j) = ω j := by
            exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ) e ω j
          rw [h]
        _ = _ := e.sum_comp (fun j : J => A i j * (E ω) j)
    _ = _ := (gaussian_product_reindex e).integral_comp'
      (fun ω => F (fun i => ∑ j, A i j * ω j))

/-- Gram entries are invariant under the same relabeling. -/
theorem mixed_gram_reindex {I J J' : Type*} [Fintype J] [Fintype J']
    (e : J' ≃ J) (A C : I → J → ℝ) (i k : I) :
    mixedGram (fun i j => C i (e j)) (fun i j => A i (e j)) i k =
      mixedGram C A i k := by
  exact e.sum_comp (fun j : J => C i j * A k j)

/-- Smooth Gaussian comparison on an arbitrary nonempty finite
coordinate set, in particular the dependent block index of Bennett. -/
theorem gaussian_linear_smooth_comparison_fintype {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (β : ℝ) (hβ : 0 < β) (A B : I → J → ℝ)
    (horth : ∀ i k j, A i j * B k j = 0)
    (hD : ∀ i k,
      0 ≤ (mixedGram B B i i - mixedGram A A i i) +
        (mixedGram B B k k - mixedGram A A k k) -
        2 * (mixedGram B B i k - mixedGram A A i k)) :
    (∫ ω : J → ℝ, smoothMaximum β
      (fun i => ∑ j, A i j * ω j) ∂(gaussianProduct J)) ≤
    ∫ ω : J → ℝ, smoothMaximum β
      (fun i => ∑ j, B i j * ω j) ∂(gaussianProduct J) := by
  classical
  let n := Fintype.card J - 1
  have hc : n+1 = Fintype.card J := by
    dsimp [n]
    have hp : 0 < Fintype.card J := Fintype.card_pos
    omega
  let e : Fin (n+1) ≃ J := Fintype.equivOfCardEq (by simpa using hc)
  let A' : I → Fin (n+1) → ℝ := fun i j => A i (e j)
  let B' : I → Fin (n+1) → ℝ := fun i j => B i (e j)
  have ho : ∀ i k j, A' i j * B' k j = 0 := fun i k j => horth i k (e j)
  have hD' : ∀ i k,
      0 ≤ (mixedGram B' B' i i - mixedGram A' A' i i) +
        (mixedGram B' B' k k - mixedGram A' A' k k) -
        2 * (mixedGram B' B' i k - mixedGram A' A' i k) := by
    intro i k
    dsimp [A', B']
    simp only [mixed_gram_reindex]
    exact hD i k
  have h := gaussian_linear_smooth_comparison n β hβ A' B' ho hD'
  change (∫ ω : Fin (n+1) → ℝ, smoothMaximum β
      (fun i => ∑ j, A i (e j) * ω j) ∂(gaussianProduct (Fin (n+1)))) ≤
    ∫ ω : Fin (n+1) → ℝ, smoothMaximum β
      (fun i => ∑ j, B i (e j) * ω j) ∂(gaussianProduct (Fin (n+1))) at h
  rw [gaussian_linear_reindex_integral e A (smoothMaximum β),
    gaussian_linear_reindex_integral e B (smoothMaximum β)] at h
  exact h

#print axioms gaussian_product_reindex
#print axioms gaussian_linear_reindex_integral
#print axioms mixed_gram_reindex
#print axioms gaussian_linear_smooth_comparison_fintype
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- The Gram formulation of increment domination is precisely the
difference of two squared coefficient distances. -/
theorem mixed_gram_increment_square {I J : Type*} [Fintype J]
    (A : I → J → ℝ) (i k : I) :
    mixedGram A A i i + mixedGram A A k k - 2 * mixedGram A A i k =
      ∑ j, (A i j - A k j)^2 := by
  unfold mixedGram
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Comparison in squared-distance form on arbitrary finite indices. -/
theorem gaussian_linear_maximum_comparison_fintype {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A B : I → J → ℝ)
    (horth : ∀ i k j, A i j * B k j = 0)
    (hinc : ∀ i k, (∑ j, (A i j - A k j)^2) ≤
      ∑ j, (B i j - B k j)^2)
    (M N : (J → ℝ) → ℝ)
    (hm : AEStronglyMeasurable M (gaussianProduct J))
    (hn : AEStronglyMeasurable N (gaussianProduct J))
    (hM : ∀ ω, ∃ k : I, M ω = (∑ j, A k j * ω j) ∧
      ∀ i, (∑ j, A i j * ω j) ≤ ∑ j, A k j * ω j)
    (hN : ∀ ω, ∃ k : I, N ω = (∑ j, B k j * ω j) ∧
      ∀ i, (∑ j, B i j * ω j) ≤ ∑ j, B k j * ω j) :
    (∫ ω, M ω ∂(gaussianProduct J)) ≤
      ∫ ω, N ω ∂(gaussianProduct J) := by
  apply integrated_softmax_comparison (gaussianProduct J)
    (fun i ω => ∑ j, A i j * ω j) (fun i ω => ∑ j, B i j * ω j) M N
  · exact gaussian_linear_selector_integrable A M hm
      (fun ω => ⟨(hM ω).choose, (hM ω).choose_spec.1⟩)
  · exact gaussian_linear_selector_integrable B N hn
      (fun ω => ⟨(hN ω).choose, (hN ω).choose_spec.1⟩)
  · exact hM
  · exact hN
  · intro β hβ
    exact gaussian_linear_smooth_maximum_integrable β hβ A
  · intro β hβ
    exact gaussian_linear_smooth_maximum_integrable β hβ B
  · intro β hβ
    apply gaussian_linear_smooth_comparison_fintype β hβ A B horth
    intro i k
    have ha := mixed_gram_increment_square A i k
    have hb := mixed_gram_increment_square B i k
    linarith only [ha, hb, hinc i k]

/-- Comparison of the two concrete finite block processes appearing in
Bennett's probabilistic estimate. -/
theorem gaussian_block_maximum_comparison
    {T C : Type*} [Fintype T] [Nonempty T] [Fintype C]
    {I J : C → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    [Nonempty (GaussianBlockIndex I J)]
    (c : C → ℝ) (v : T → (b : C) → I b → ℝ)
    (w : T → (b : C) → J b → ℝ)
    (M N : (GaussianBlockIndex I J → ℝ) → ℝ)
    (hm : AEStronglyMeasurable M (gaussianProduct (GaussianBlockIndex I J)))
    (hn : AEStronglyMeasurable N (gaussianProduct (GaussianBlockIndex I J)))
    (hM : ∀ ω, ∃ k : T,
      M ω = (∑ j, tensorCoefficients c (v k) (w k) j * ω (Sum.inl j)) ∧
      ∀ i, (∑ j, tensorCoefficients c (v i) (w i) j * ω (Sum.inl j)) ≤
        ∑ j, tensorCoefficients c (v k) (w k) j * ω (Sum.inl j))
    (hN : ∀ ω, ∃ k : T,
      N ω = (∑ j, comparisonCoefficients c (v k) (w k) j * ω (Sum.inr j)) ∧
      ∀ i, (∑ j, comparisonCoefficients c (v i) (w i) j * ω (Sum.inr j)) ≤
        ∑ j, comparisonCoefficients c (v k) (w k) j * ω (Sum.inr j)) :
    (∫ ω, M ω ∂(gaussianProduct (GaussianBlockIndex I J))) ≤
      ∫ ω, N ω ∂(gaussianProduct (GaussianBlockIndex I J)) := by
  classical
  let A : T → GaussianBlockIndex I J → ℝ :=
    fun i => Sum.elim (tensorCoefficients c (v i) (w i)) (fun _ => 0)
  let B : T → GaussianBlockIndex I J → ℝ :=
    fun i => Sum.elim (fun _ => 0) (comparisonCoefficients c (v i) (w i))
  refine gaussian_linear_maximum_comparison_fintype A B ?_ ?_ M N hm hn ?_ ?_
  · intro i k j
    cases j <;> simp [A, B]
  · intro i k
    simp only [A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero, zero_add,
      Fintype.sum_sigma, Fintype.sum_prod_type, tensorCoefficients, comparisonCoefficients,
      ← mul_sub, mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    simpa only [mul_add] using weighted_block_increments c (v i) (v k) (w i) (w k)
  · intro ω
    simpa [A, Fintype.sum_sum_type] using hM ω
  · intro ω
    simpa only [B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, zero_add] using hN ω

#print axioms mixed_gram_increment_square
#print axioms gaussian_linear_maximum_comparison_fintype
#print axioms gaussian_block_maximum_comparison
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- Explicit separation of the two Gaussian comparison processes.
This exposes the U and V terms that must be estimated separately. -/
theorem gaussian_comparison_split
    {C : Type*} [Fintype C]
    {I J : C → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    (c : C → ℝ) (v : (b : C) → I b → ℝ)
    (w : (b : C) → J b → ℝ)
    (ω : GaussianBlockIndex I J → ℝ) :
    (∑ j, comparisonCoefficients c v w j * ω (Sum.inr j)) =
      (∑ b, c b * norm2 (w b) *
        ∑ i, v b i * ω (Sum.inr (Sum.inl ⟨b,i⟩))) +
      (∑ b, c b * norm2 (v b) *
        ∑ j, w b j * ω (Sum.inr (Sum.inr ⟨b,j⟩))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma,
    comparisonCoefficients, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Any integrable pointwise envelopes for U and V bound the Gaussian
tensor maximum. This packages the precise remaining analytic interface
without presupposing the desired dyadic estimate. -/
theorem gaussian_block_maximum_le_envelopes
    {T C : Type*} [Fintype T] [Nonempty T] [Fintype C]
    {I J : C → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    [Nonempty (GaussianBlockIndex I J)]
    (c : C → ℝ) (v : T → (b : C) → I b → ℝ)
    (w : T → (b : C) → J b → ℝ)
    (M N U V : (GaussianBlockIndex I J → ℝ) → ℝ)
    (hm : AEStronglyMeasurable M (gaussianProduct (GaussianBlockIndex I J)))
    (hn : Integrable N (gaussianProduct (GaussianBlockIndex I J)))
    (hU : Integrable U (gaussianProduct (GaussianBlockIndex I J)))
    (hV : Integrable V (gaussianProduct (GaussianBlockIndex I J)))
    (hM : ∀ ω, ∃ k : T,
      M ω = (∑ j, tensorCoefficients c (v k) (w k) j * ω (Sum.inl j)) ∧
      ∀ i, (∑ j, tensorCoefficients c (v i) (w i) j * ω (Sum.inl j)) ≤
        ∑ j, tensorCoefficients c (v k) (w k) j * ω (Sum.inl j))
    (hN : ∀ ω, ∃ k : T,
      N ω = (∑ j, comparisonCoefficients c (v k) (w k) j * ω (Sum.inr j)) ∧
      ∀ i, (∑ j, comparisonCoefficients c (v i) (w i) j * ω (Sum.inr j)) ≤
        ∑ j, comparisonCoefficients c (v k) (w k) j * ω (Sum.inr j))
    (hu : ∀ ω k, (∑ b, c b * norm2 (w k b) *
        ∑ i, v k b i * ω (Sum.inr (Sum.inl ⟨b,i⟩))) ≤ U ω)
    (hv : ∀ ω k, (∑ b, c b * norm2 (v k b) *
        ∑ j, w k b j * ω (Sum.inr (Sum.inr ⟨b,j⟩))) ≤ V ω) :
    (∫ ω, M ω ∂(gaussianProduct (GaussianBlockIndex I J))) ≤
      (∫ ω, U ω ∂(gaussianProduct (GaussianBlockIndex I J))) +
      ∫ ω, V ω ∂(gaussianProduct (GaussianBlockIndex I J)) := by
  calc
    _ ≤ ∫ ω, N ω ∂(gaussianProduct (GaussianBlockIndex I J)) :=
      gaussian_block_maximum_comparison c v w M N hm hn.aestronglyMeasurable hM hN
    _ ≤ ∫ ω, (U ω + V ω) ∂(gaussianProduct (GaussianBlockIndex I J)) := by
      apply integral_mono hn (hU.add hV)
      intro ω
      obtain ⟨k, hk, _⟩ := hN ω
      rw [hk, gaussian_comparison_split]
      exact add_le_add (hu ω k) (hv ω k)
    _ = _ := integral_add hU hV

#print axioms gaussian_comparison_split
#print axioms gaussian_block_maximum_le_envelopes
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Hölder's inequality in the precise finite norm convention of
MatrixWeakBound. -/
theorem finite_lp_holder {J : Type*} [Fintype J]
    (u v : ℝ) (huv : u.HolderConjugate v) (a b : J → ℝ) :
    (∑ j, a j * b j) ≤ finiteLp u a * finiteLp v b := by
  exact Real.inner_le_Lp_mul_Lq Finset.univ a b huv

/-- Every nonnegative real absolute moment of a standard Gaussian
coordinate is integrable, not just integer moments. -/
theorem gaussian_coordinate_abs_rpow_integrable {J : Type*}
    [Fintype J] (j : J) (u : ℝ) (hu : 0 ≤ u) :
    Integrable (fun ω : J → ℝ => |ω j|^u) (gaussianProduct J) := by
  have h := gaussian_memLp (gaussianProduct J) (fun ω : J → ℝ => ω j)
    (gaussian_product_coordinate_law j) ⟨u, hu⟩
  simpa only [Real.norm_eq_abs, ENNReal.coe_toReal] using h.integrable_norm_rpow'

/-- The weighted sum of Gaussian coordinate absolute moments has the
exact expected value given by the common scalar Gaussian moment. -/
theorem gaussian_weighted_moment_integral {J : Type*}
    [Fintype J] (u : ℝ) (hu : 0 ≤ u) (a : J → ℝ) :
    (∫ ω : J → ℝ, ∑ j, a j * |ω j|^u ∂(gaussianProduct J)) =
      (∑ j, a j) * ∫ x : ℝ, |x|^u ∂(gaussianReal 0 1) := by
  have hi : ∀ j, Integrable (fun ω : J → ℝ => a j * |ω j|^u)
      (gaussianProduct J) :=
    fun j => (gaussian_coordinate_abs_rpow_integrable j u hu).const_mul (a j)
  rw [integral_finset_sum Finset.univ (fun j _ => hi j), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  congr 1
  have hm : Measurable (fun x : ℝ => |x|^u) := by fun_prop
  have h := integral_map (μ := gaussianProduct J)
    (φ := fun ω : J → ℝ => ω j) (measurable_pi_apply j).aemeasurable
    (f := fun x : ℝ => |x|^u) hm.aestronglyMeasurable
  rw [gaussian_product_coordinate_law j] at h
  exact h.symm

/-- Sublinear powers of nonnegative integrable functions are integrable
on a probability space; the bound is independent of dimension. -/
theorem integrable_sublinear_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Integrable X μ) (h0 : ∀ ω, 0 ≤ X ω)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Integrable (fun ω => (X ω)^r) μ := by
  have hm : AEStronglyMeasurable (fun ω => (X ω)^r) μ :=
    (Real.continuous_rpow_const hr).comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hC : Integrable (fun ω => 1 + X ω) μ := (integrable_const 1).add hX
  apply hC.mono' hm
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (h0 ω) _)]
  by_cases hx : X ω ≤ 1
  · have hh := Real.rpow_le_rpow (h0 ω) hx hr
    rw [Real.one_rpow] at hh
    linarith [h0 ω]
  · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) hr1
    rw [Real.rpow_one] at hh
    linarith

/-- Jensen's inequality applied to a weighted Gaussian moment sum.
This bounds the expected weighted l_u norm using a single scalar
Gaussian moment, with no dimension-dependent multiplicative loss. -/
theorem gaussian_weighted_norm_expectation {J : Type*}
    [Fintype J] (u : ℝ) (hu : 1 ≤ u) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (∫ ω : J → ℝ, (∑ j, a j * |ω j|^u)^(1/u) ∂(gaussianProduct J)) ≤
      ((∑ j, a j) * ∫ x : ℝ, |x|^u ∂(gaussianReal 0 1))^(1/u) := by
  let X : (J → ℝ) → ℝ := fun ω => ∑ j, a j * |ω j|^u
  have hi : Integrable X (gaussianProduct J) :=
    integrable_finset_sum Finset.univ (fun j _ =>
      (gaussian_coordinate_abs_rpow_integrable j u (by linarith)).const_mul (a j))
  have h0 : ∀ ω, 0 ≤ X ω := fun ω =>
    Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (Real.rpow_nonneg (abs_nonneg _) _)
  have hr : 0 ≤ 1/u := by positivity
  have hr1 : 1/u ≤ 1 := (div_le_iff₀ (by linarith : 0 < u)).2 (by linarith)
  have hj := (Real.concaveOn_rpow hr hr1).le_map_integral
    (Real.continuous_rpow_const hr).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall h0) hi
    (integrable_sublinear_rpow (gaussianProduct J) X hi h0 (1/u) hr hr1)
  change (∫ ω, (X ω)^(1/u) ∂(gaussianProduct J)) ≤
    (∫ ω, X ω ∂(gaussianProduct J))^(1/u) at hj
  unfold X at hj
  rw [gaussian_weighted_moment_integral u (by linarith) a] at hj
  exact hj

#print axioms finite_lp_holder
#print axioms gaussian_coordinate_abs_rpow_integrable
#print axioms gaussian_weighted_moment_integral
#print axioms integrable_sublinear_rpow
#print axioms gaussian_weighted_norm_expectation
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- A blockwise Cauchy--Schwarz estimate that retains the individual
block l2 masses rather than replacing them by a global l2 norm. -/
theorem gaussian_U_blockwise_bound {C : Type*} [Fintype C]
    {I J : C → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    (c : C → ℝ) (hc : ∀ b, 0 ≤ c b)
    (v : (b : C) → I b → ℝ) (w : (b : C) → J b → ℝ)
    (g : (b : C) → I b → ℝ) :
    (∑ b, c b * norm2 (w b) * ∑ i, v b i * g b i) ≤
      ∑ b, c b * norm2 (w b) * (norm2 (v b) * norm2 (g b)) := by
  apply Finset.sum_le_sum
  intro b _
  exact mul_le_mul_of_nonneg_left (dot_le_norm2 (v b) (g b))
    (mul_nonneg (hc b) (Real.sqrt_nonneg _))

/-- The analogous pointwise bound for V, preserving each block's
row norm. -/
theorem gaussian_V_blockwise_bound {C : Type*} [Fintype C]
    {I J : C → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    (c : C → ℝ) (hc : ∀ b, 0 ≤ c b)
    (v : (b : C) → I b → ℝ) (w : (b : C) → J b → ℝ)
    (g : (b : C) → J b → ℝ) :
    (∑ b, c b * norm2 (v b) * ∑ j, w b j * g b j) ≤
      ∑ b, c b * norm2 (v b) * (norm2 (w b) * norm2 (g b)) := by
  exact gaussian_U_blockwise_bound c hc w v g

/-- A weighted Gaussian Euclidean norm has expectation at most the
square root of the total weight. This uses the actual second moment
of the standard Gaussian. -/
theorem gaussian_weighted_l2_expectation {J : Type*}
    [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (∫ ω : J → ℝ, Real.sqrt (∑ j, a j * (ω j)^2) ∂(gaussianProduct J)) ≤
      Real.sqrt (∑ j, a j) := by
  have h := gaussian_weighted_norm_expectation (J := J) 2 (by norm_num) a ha
  have hm : (∫ x : ℝ, |x| ^ (2 : ℝ) ∂(ProbabilityTheory.gaussianReal 0 1)) = 1 := by
    have hh := gaussian_second_moment_one (ProbabilityTheory.gaussianReal 0 1)
      (fun x : ℝ => x) (by simp)
    simpa only [Real.rpow_two, sq_abs] using hh
  rw [hm, mul_one] at h
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using h

#print axioms gaussian_U_blockwise_bound
#print axioms gaussian_V_blockwise_bound
#print axioms gaussian_weighted_l2_expectation
end Bennett


namespace Bennett
open scoped BigOperators

/-- A finite real l_u norm is bounded by K whenever all pairings
against the unit l_v ball are bounded by K. This proves the direction
of duality needed to turn the Gaussian bilinear estimate into a
MatrixWeakBound. -/
theorem finite_lp_le_of_unit_pairings {J : Type*} [Fintype J]
    (u v : ℝ) (huv : u.HolderConjugate v)
    (x : J → ℝ) (K : ℝ)
    (h : ∀ z : J → ℝ, finiteLp v z ≤ 1 →
      (∑ j, x j * z j) ≤ K) :
    finiteLp u x ≤ K := by
  classical
  let a : J → NNReal := fun j => ⟨|x j|, abs_nonneg _⟩
  have hmax := NNReal.isGreatest_Lp Finset.univ a huv
  obtain ⟨b, hb, he⟩ := hmax.1
  have hb' : (∑ j, (b j)^v) ≤ (1 : NNReal) := hb
  have hbR : (∑ j, (b j : ℝ)^v) ≤ (1 : ℝ) := by
    exact_mod_cast hb'
  have heR : (∑ j, |x j| * (b j : ℝ)) = finiteLp u x := by
    have he' : (∑ j, a j * b j) = (∑ j, a j ^ u) ^ (1/u) := he
    have hh := congrArg (fun z : NNReal => (z : ℝ)) he'
    simpa only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_rpow, a,
      NNReal.coe_mk, finiteLp] using hh
  let z : J → ℝ := fun j => if 0 ≤ x j then (b j : ℝ) else -(b j : ℝ)
  have hzabs (j : J) : |z j| = (b j : ℝ) := by
    dsimp [z]
    split_ifs <;> simp [abs_of_nonneg (b j).coe_nonneg]
  have hz : finiteLp v z ≤ 1 := by
    unfold finiteLp
    simp only [hzabs]
    calc
      _ ≤ (1 : ℝ)^(1/v) := Real.rpow_le_rpow
        (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (b j).coe_nonneg _) hbR
        (div_nonneg (by norm_num) huv.symm.pos.le)
      _ = _ := Real.one_rpow _
  have hp (j : J) : x j * z j = |x j| * (b j : ℝ) := by
    dsimp [z]
    split_ifs with h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg (lt_of_not_ge h0)]
      ring
  have hh := h z hz
  simp only [hp] at hh
  rwa [heR] at hh

/-- Exact bilinear test for the finite weak column norm.
No approximation or dimension-dependent constants are introduced. -/
theorem matrix_weak_bound_of_bilinear_test {I J : Type*}
    [Fintype I] [Fintype J] (p s u K : ℝ)
    (hsu : s.HolderConjugate u) (A : J → I → ℝ)
    (h : ∀ (y : J → ℝ) (z : I → ℝ),
      finiteLp (p/(p-1)) y ≤ 1 → finiteLp u z ≤ 1 →
      (∑ i, ∑ j, A j i * y j * z i) ≤ K) :
    MatrixWeakBound p s A K := by
  intro y hy
  apply finite_lp_le_of_unit_pairings s u hsu
  intro z hz
  have hh := h y z hy hz
  calc
    (∑ i, (∑ j, A j i * y j) * z i) =
        ∑ i, ∑ j, A j i * y j * z i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
    _ ≤ K := hh

#print axioms finite_lp_le_of_unit_pairings
#print axioms matrix_weak_bound_of_bilinear_test
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The sign indexed by a Boolean, with values in the real field. -/
def boolRealSign (b : Bool) : ℝ := if b then 1 else -1

/-- The independent standard Gaussian product is invariant under
arbitrary deterministic coordinate sign changes. -/
theorem gaussian_product_sign_preserving {J : Type*} [Fintype J]
    (e : J → Bool) :
    MeasurePreserving (fun ω : J → ℝ => fun j => boolRealSign (e j) * ω j)
      (gaussianProduct J) (gaussianProduct J) := by
  apply measurePreserving_pi (fun _ : J => gaussianReal 0 1)
    (fun _ : J => gaussianReal 0 1)
  intro j
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  change Measure.map (fun x : ℝ => boolRealSign (e j) * x) (gaussianReal 0 1) = gaussianReal 0 1
  cases h : e j
  · simpa [boolRealSign, h] using
      (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1 : ℝ))
  · simp [boolRealSign, h, Measure.map_id' ]

/-- The expectation of any measurable real functional is unchanged
by the same coordinate sign changes. -/
theorem gaussian_sign_integral_invariant {J : Type*} [Fintype J]
    (e : J → Bool) (F : (J → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω : J → ℝ, F (fun j => boolRealSign (e j) * ω j) ∂(gaussianProduct J)) =
      ∫ ω, F ω ∂(gaussianProduct J) := by
  have h := gaussian_product_sign_preserving e
  rw [← integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, h.map_eq]

/-- Reversing precisely those Boolean signs for which a coordinate
is negative is an involutive permutation of all sign vectors. -/
noncomputable def signAdjustEquiv {J : Type*} (ω : J → ℝ) : (J → Bool) ≃ (J → Bool) where
  toFun e j := if 0 ≤ ω j then e j else !(e j)
  invFun e j := if 0 ≤ ω j then e j else !(e j)
  left_inv e := by
    funext j
    by_cases h : 0 ≤ ω j <;> simp [h]
  right_inv e := by
    funext j
    by_cases h : 0 ≤ ω j <;> simp [h]

theorem sign_adjust_abs {J : Type*} (ω : J → ℝ) (e : J → Bool) (j : J) :
    boolRealSign (signAdjustEquiv ω e j) * ω j =
      boolRealSign (e j) * |ω j| := by
  change boolRealSign (if 0 ≤ ω j then e j else !(e j)) * ω j = _
  by_cases h : 0 ≤ ω j
  · simp [h, abs_of_nonneg h]
  · have hn : ω j < 0 := lt_of_not_ge h
    cases he : e j <;> simp [h, he, boolRealSign, abs_of_neg hn]

/-- Pointwise symmetrization: averaging a functional over all sign
changes is the same before and after taking absolute values. -/
theorem sign_sum_abs_eq {J : Type*} [Fintype J] [DecidableEq J]
    (ω : J → ℝ) (F : (J → ℝ) → ℝ) :
    (∑ e : J → Bool, F (fun j => boolRealSign (e j) * |ω j|)) =
      ∑ e : J → Bool, F (fun j => boolRealSign (e j) * ω j) := by
  classical
  calc
    _ = ∑ e : J → Bool, F (fun j =>
        boolRealSign (signAdjustEquiv ω e j) * ω j) := by
      apply Finset.sum_congr rfl
      intro e _
      congr 1
      funext j
      exact (sign_adjust_abs ω e j).symm
    _ = _ := (signAdjustEquiv ω).sum_comp
      (fun e => F (fun j => boolRealSign (e j) * ω j))

#print axioms gaussian_product_sign_preserving
#print axioms gaussian_sign_integral_invariant
#print axioms sign_adjust_abs
#print axioms sign_sum_abs_eq
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Averaging the absolute Gaussian coordinates over all sign patterns
gives the same integrated functional as averaging the original ones.
No probabilistic independence assertion about signs is needed. -/
theorem integrated_sign_symmetrization {J : Type*} [Fintype J] [DecidableEq J]
    (F : (J → ℝ) → ℝ) (hF : Measurable F)
    (hi : ∀ e : J → Bool, Integrable
      (fun ω : J → ℝ => F (fun j => boolRealSign (e j) * |ω j|))
      (gaussianProduct J))
    (hG : Integrable F (gaussianProduct J)) :
    (∑ e : J → Bool, ∫ ω : J → ℝ,
      F (fun j => boolRealSign (e j) * |ω j|) ∂(gaussianProduct J)) =
      (Fintype.card (J → Bool) : ℝ) * ∫ ω, F ω ∂(gaussianProduct J) := by
  classical
  have hgi (e : J → Bool) : Integrable
      (fun ω : J → ℝ => F (fun j => boolRealSign (e j) * ω j))
      (gaussianProduct J) := by
    exact ((gaussian_product_sign_preserving e).integrable_comp hG.aestronglyMeasurable).2 hG
  calc
    _ = ∫ ω : J → ℝ, ∑ e : J → Bool,
        F (fun j => boolRealSign (e j) * |ω j|) ∂(gaussianProduct J) :=
      (integral_finset_sum Finset.univ (fun e _ => hi e)).symm
    _ = ∫ ω : J → ℝ, ∑ e : J → Bool,
        F (fun j => boolRealSign (e j) * ω j) ∂(gaussianProduct J) := by
      apply integral_congr_ae
      filter_upwards with ω
      exact sign_sum_abs_eq ω F
    _ = ∑ e : J → Bool, ∫ ω : J → ℝ,
        F (fun j => boolRealSign (e j) * ω j) ∂(gaussianProduct J) :=
      integral_finset_sum Finset.univ (fun e _ => hgi e)
    _ = _ := by
      simp_rw [gaussian_sign_integral_invariant _ F hF]
      simp [nsmul_eq_mul]

/-- Jensen comparison for a convex positively homogeneous functional
on a finite real coordinate space. The common first absolute Gaussian
moment is the only factor in the Rademacher-to-Gaussian comparison. -/
theorem sign_average_le_gaussian_integral {J : Type*} [Fintype J] [DecidableEq J]
    (F : (J → ℝ) → ℝ) (hF : Continuous F)
    (hc : ConvexOn ℝ Set.univ F)
    (hh : ∀ (a : ℝ), 0 ≤ a → ∀ x : J → ℝ, F (a • x) = a * F x)
    (hi : ∀ e : J → Bool, Integrable
      (fun ω : J → ℝ => F (fun j => boolRealSign (e j) * |ω j|))
      (gaussianProduct J))
    (hG : Integrable F (gaussianProduct J))
    (m : ℝ) (hm : 0 < m)
    (hmj : ∀ j : J, (∫ ω : J → ℝ, |ω j| ∂(gaussianProduct J)) = m) :
    m * (∑ e : J → Bool, F (fun j => boolRealSign (e j))) ≤
      (Fintype.card (J → Bool) : ℝ) * ∫ ω, F ω ∂(gaussianProduct J) := by
  classical
  rw [Finset.mul_sum, ← integrated_sign_symmetrization F hF.measurable hi hG]
  apply Finset.sum_le_sum
  intro e _
  let X : (J → ℝ) → (J → ℝ) :=
    fun ω j => boolRealSign (e j) * |ω j|
  have hcoord (j : J) : Integrable (fun ω => X ω j) (gaussianProduct J) := by
    have h := gaussian_coordinate_abs_rpow_integrable j 1 (by norm_num)
    simp only [Real.rpow_one] at h
    exact h.const_mul _
  let E : J → (J → ℝ) := fun j k => if k = j then 1 else 0
  have hexpand (ω : J → ℝ) : X ω = ∑ j, X ω j • E j := by
    funext k
    simp [E, Finset.sum_apply, Pi.smul_apply]
  have hX : Integrable X (gaussianProduct J) := by
    have hs := integrable_finset_sum Finset.univ
      (fun j _ => (hcoord j).smul_const (E j))
    exact hs.congr (Filter.Eventually.of_forall fun ω => (hexpand ω).symm)
  have hint : (∫ ω, X ω ∂(gaussianProduct J)) =
      m • (fun j => boolRealSign (e j)) := by
    funext j
    have hEval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).integral_comp_comm hX
    change (∫ ω, X ω j ∂(gaussianProduct J)) =
      (∫ ω, X ω ∂(gaussianProduct J)) j at hEval
    rw [← hEval]
    change (∫ ω : J → ℝ, boolRealSign (e j) * |ω j| ∂(gaussianProduct J)) =
      m * boolRealSign (e j)
    rw [integral_const_mul, hmj j, mul_comm]
  have hj := hc.map_integral_le hF.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun ω => Set.mem_univ (X ω)) hX (hi e)
  rw [hint, hh m hm.le] at hj
  exact hj

#print axioms integrated_sign_symmetrization
#print axioms sign_average_le_gaussian_integral
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The first absolute moment of the standard Gaussian is strictly
positive: its second moment excludes a zero first moment. -/
theorem gaussian_first_abs_moment_pos :
    0 < ∫ x : ℝ, |x| ∂(gaussianReal 0 1) := by
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    have h := gaussian_power_integrable (gaussianReal 0 1)
      (fun x : ℝ => x) (by simp) 1
    simpa only [pow_one, Real.norm_eq_abs] using h.norm
  apply lt_of_le_of_ne (integral_nonneg fun x => abs_nonneg x)
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg
    (fun x : ℝ => abs_nonneg x) hi).1 hz.symm
  have hsq : (∫ x : ℝ, x^2 ∂(gaussianReal 0 1)) = 0 := by
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂(gaussianReal 0 1) := by
        apply integral_congr_ae
        filter_upwards [hzero] with x hx
        have hx' : x = 0 := abs_eq_zero.mp hx
        simp [hx']
      _ = _ := by simp
  have hone := gaussian_second_moment_one (gaussianReal 0 1)
    (fun x : ℝ => x) (by simp)
  linarith

/-- All product coordinates share the same first absolute moment. -/
theorem gaussian_coordinate_first_abs_moment {J : Type*}
    [Fintype J] (j : J) :
    (∫ ω : J → ℝ, |ω j| ∂(gaussianProduct J)) =
      ∫ x : ℝ, |x| ∂(gaussianReal 0 1) := by
  have h := integral_map (μ := gaussianProduct J)
    (φ := fun ω : J → ℝ => ω j) (measurable_pi_apply j).aemeasurable
    (f := fun x : ℝ => |x|) continuous_abs.measurable.aestronglyMeasurable
  rw [gaussian_product_coordinate_law j] at h
  exact h.symm

/-- Existence of a sign choice controlled by the Gaussian mean.
The sole comparison constant is the positive scalar first moment. -/
theorem exists_sign_le_gaussian_mean {J : Type*} [Fintype J] [DecidableEq J]
    (F : (J → ℝ) → ℝ) (hF : Continuous F)
    (hc : ConvexOn ℝ Set.univ F)
    (hh : ∀ (a : ℝ), 0 ≤ a → ∀ x : J → ℝ, F (a • x) = a * F x)
    (hi : ∀ e : J → Bool, Integrable
      (fun ω : J → ℝ => F (fun j => boolRealSign (e j) * |ω j|))
      (gaussianProduct J))
    (hG : Integrable F (gaussianProduct J))
    (K : ℝ) (hK : (∫ ω, F ω ∂(gaussianProduct J)) ≤ K) :
    ∃ e : J → Bool, F (fun j => boolRealSign (e j)) ≤
      K / (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) := by
  let m := ∫ x : ℝ, |x| ∂(gaussianReal 0 1)
  have hm : 0 < m := gaussian_first_abs_moment_pos
  have h := sign_average_le_gaussian_integral F hF hc hh hi hG m hm
    (fun j => gaussian_coordinate_first_abs_moment j)
  change ∃ e : J → Bool, F (fun j => boolRealSign (e j)) ≤ K/m
  apply exists_le_of_finite_average (fun e : J → Bool =>
    F (fun j => boolRealSign (e j))) (K/m)
  have hc0 : 0 ≤ (Fintype.card (J → Bool) : ℝ) := by positivity
  apply (mul_le_mul_right hm).1
  calc
    _ = m * (∑ e : J → Bool, F (fun j => boolRealSign (e j))) := by ring
    _ ≤ (Fintype.card (J → Bool) : ℝ) * ∫ ω, F ω ∂(gaussianProduct J) := h
    _ ≤ (Fintype.card (J → Bool) : ℝ) * K :=
      mul_le_mul_of_nonneg_left hK hc0
    _ = _ := by rw [mul_assoc, div_mul_cancel₀ K hm.ne']

#print axioms gaussian_first_abs_moment_pos
#print axioms gaussian_coordinate_first_abs_moment
#print axioms exists_sign_le_gaussian_mean
end Bennett


namespace Bennett
open scoped BigOperators

/-- The exponents needed in the Gaussian weak-bound proof. Here u is
the conjugate of s0 and d is the reciprocal of r0. -/
theorem critical_gaussian_exponent_relations
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    let u := s0 p q / (s0 p q - 1)
    1 < u ∧ u < 2 ∧ p < u ∧
      1/r0 p q = 1/p - 1/u ∧
      1/p - 1/2 = (1/r0 p q) + (1/u - 1/2) := by
  dsimp only
  have hs := s0_gt_two hp hpq hq
  have hsp := s0_lt_conjugate hp hpq hq
  have hpos : 0 < s0 p q - 1 := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hh : s0 p q * (p-1) < p := (lt_div_iff₀ hp1).1 hsp
  have hu1 : 1 < s0 p q / (s0 p q - 1) := (lt_div_iff₀ hpos).2 (by linarith)
  have hu2 : s0 p q / (s0 p q - 1) < 2 := (div_lt_iff₀ hpos).2 (by linarith)
  have hpu : p < s0 p q / (s0 p q - 1) :=
    (lt_div_iff₀ hpos).2 (by nlinarith only [hh])
  have hinv : 1/(s0 p q / (s0 p q - 1)) = 1 - 1/s0 p q := by
    field_simp [ne_of_gt hpos, show s0 p q ≠ 0 by linarith]
  have hd := critical_first hp hpq hq
  exact ⟨hu1, hu2, hpu, by linarith, by linarith⟩

#print axioms critical_gaussian_exponent_relations
end Bennett


namespace Bennett
open scoped BigOperators

/-- Summing l2-controlled contributions over L levels incurs exactly
the critical l_p versus l2 power, not a factor L. -/
theorem critical_level_sum_bound (L : ℕ) (p : ℝ)
    (hp : 1 < p) (hp2 : p < 2)
    (a : Fin L → ℝ) (ha : ∀ l, 0 ≤ a l)
    (K : ℝ) (hK : 0 ≤ K)
    (h : (∑ l, (a l)^2) ≤ K^2) :
    finiteLp p a ≤ (L : ℝ)^(1/p-1/2) * K := by
  let t : ℝ := 2/p
  let v : ℝ := t/(t-1)
  have ht : 1 < t := (lt_div_iff₀ (by linarith : 0 < p)).2 (by linarith)
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have hv0 : 0 < v := div_pos ht0 (sub_pos.mpr ht)
  have htv : t.HolderConjugate v := Real.HolderConjugate.conjExponent ht
  have hprod : p*t = 2 := by dsimp [t]; field_simp
  have h1 : 1/t = p/2 := by dsimp [t]; field_simp
  have h2 : 1/v = 1-p/2 := by
    dsimp [v]
    field_simp [ne_of_gt ht0, show t-1 ≠ 0 by linarith]
    nlinarith [h1, show p*t = 2 from hprod]
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun l : Fin L => (a l)^p) (fun _ => (1 : ℝ)) htv
  simp only [mul_one, abs_of_nonneg (Real.rpow_nonneg (ha _) _),
    ← Real.rpow_mul (ha _), hprod, Real.rpow_two, abs_one, Real.one_rpow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  rw [h1, h2] at hh
  have hsum : 0 ≤ ∑ l, (a l)^p :=
    Finset.sum_nonneg fun l _ => Real.rpow_nonneg (ha l) _
  have hpow : 0 ≤ 1/p := by positivity
  have he := Real.rpow_le_rpow hsum hh hpow
  have hA : 0 ≤ ∑ l, (a l)^2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul hA, ← Real.rpow_mul (Nat.cast_nonneg L)] at he
  have hpp : p/2*(1/p) = 1/2 := by field_simp [hp0.ne']; ring
  have hLL : (1-p/2)*(1/p) = 1/p-1/2 := by rw [sub_mul, one_mul, hpp]
  rw [hpp, hLL, ← Real.sqrt_eq_rpow] at he
  have hsqrt : Real.sqrt (∑ l, (a l)^2) ≤ K := by
    calc
      _ ≤ Real.sqrt (K^2) := Real.sqrt_le_sqrt h
      _ = K := Real.sqrt_sq hK
  have hf : finiteLp p a = (∑ l, (a l)^p)^(1/p) := by
    unfold finiteLp
    simp only [abs_of_nonneg (ha _)]
  rw [hf]
  calc
    _ ≤ Real.sqrt (∑ l, (a l)^2) * (L : ℝ)^(1/p-1/2) := he
    _ ≤ K * (L : ℝ)^(1/p-1/2) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := mul_comm _ _

#print axioms critical_level_sum_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- The head part of the rearrangement estimate in Proposition corner:
the reverse triangular geometric kernel has uniformly bounded column
mass. This is the companion to the already proved dyadic V tail. -/
theorem dyadic_head_mass_bound (n : ℕ) (s d : ℝ)
    (hs : 0 < s) (hd : 0 < d)
    (A B : Fin n → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hlocal : ∀ j, A j ≤ (2 : ℝ)^((j.val : ℝ)*(s*d)) * (B j)^s) :
    (∑ l : Fin n, (2 : ℝ)^(-(l.val : ℝ)*(s*d)) *
      ∑ j : Fin n, if j ≤ l then A j else 0) ≤
      (1/(1-(2 : ℝ)^(-(s*d)))) * ∑ j, (B j)^s := by
  classical
  let ρ : ℝ := (2 : ℝ)^(-(s*d))
  have hsd : 0 < s*d := mul_pos hs hd
  obtain ⟨hρ,hρ1⟩ := dyadic_tail_ratio_lt_one (s*d) hsd
  obtain ⟨hr,_⟩ := geometric_kernel_row_col_bound n ρ hρ hρ1
  have hterm (l j : Fin n) :
      (2 : ℝ)^(-(l.val : ℝ)*(s*d)) * (if j ≤ l then A j else 0) ≤
        (if j ≤ l then ρ^(l.val-j.val) else 0) * (B j)^s := by
    by_cases hj : j ≤ l
    · simp only [if_pos hj]
      calc
        _ ≤ (2 : ℝ)^(-(l.val : ℝ)*(s*d)) *
            ((2 : ℝ)^((j.val : ℝ)*(s*d)) * (B j)^s) :=
          mul_le_mul_of_nonneg_left (hlocal j) (by positivity)
        _ = ((2 : ℝ)^((j.val : ℝ)*(s*d)) *
            (2 : ℝ)^(-(l.val : ℝ)*(s*d))) * (B j)^s := by ring
        _ = _ := by rw [dyadic_scale_ratio (s*d) j.val l.val hj]
    · simp [hj]
  calc
    _ = ∑ l : Fin n, ∑ j : Fin n,
        (2 : ℝ)^(-(l.val : ℝ)*(s*d)) * (if j ≤ l then A j else 0) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ l : Fin n, ∑ j : Fin n,
        (if j ≤ l then ρ^(l.val-j.val) else 0) * (B j)^s :=
      Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => hterm l j
    _ = ∑ j : Fin n, (∑ l : Fin n,
        if j ≤ l then ρ^(l.val-j.val) else 0) * (B j)^s := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ j : Fin n, (1/(1-ρ)) * (B j)^s :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hr j) (Real.rpow_nonneg (hB j) _)
    _ = _ := by rw [← Finset.mul_sum]

/-- Finite shell Hölder estimate in power form. The shell cardinal
exponent is exactly s*d = 1-s/u in Proposition corner. -/
theorem dyadic_head_shell_holder (n : ℕ) (s u d : ℝ)
    (hs : 0 < s) (hsu : s < u) (hd : d = 1/s-1/u)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (B : Fin n → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hp : ∀ j : Fin n, (B j)^u =
      ∑ i : Fin (2^j.val), (a (2^j.val+i.val))^u) (j : Fin n) :
    (∑ i : Fin (2^j.val), (a (2^j.val+i.val))^s) ≤
      (2 : ℝ)^((j.val : ℝ)*(s*d)) * (B j)^s := by
  have hu : 0 < u := lt_trans hs hsu
  let t : ℝ := u/s
  have ht : 1 ≤ t := (le_div_iff₀ hs).2 (by simpa using hsu.le)
  have hst : s*t = u := by dsimp [t]; field_simp
  have hinv : t⁻¹ = s/u := by dsimp [t]; field_simp
  have he : 1-t⁻¹ = s*d := by
    rw [hinv, hd]
    field_simp
    ring
  have hroot : u*t⁻¹ = s := by rw [hinv]; field_simp
  have h := Real.inner_le_weight_mul_Lp_of_nonneg
    (Finset.univ : Finset (Fin (2^j.val))) ht
    (fun _ => (1 : ℝ)) (fun i => (a (2^j.val+i.val))^s)
    (fun _ => by norm_num) (fun i => Real.rpow_nonneg (ha _) _)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Real.rpow_mul (ha _), hst] at h
  rw [he, ← hp j, ← Real.rpow_mul (hB j), hroot] at h
  push_cast at h
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))] at h
  exact h

#print axioms dyadic_head_mass_bound
#print axioms dyadic_head_shell_holder
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- Independent copies of a Gaussian process, indexed by a block label.
The comparison process below uses shared coordinates and an additional
scalar per label, avoiding a separate Gaussian concentration theorem. -/
noncomputable def replicatedGaussianCoefficients
    {B T J K : Type*} [DecidableEq B] (a : T → J → ℝ) :
    B × T → (B × J) ⊕ (K ⊕ B) → ℝ :=
  fun t => Sum.elim (fun k => if k.1 = t.1 then a t.2 k.2 else 0) (fun _ => 0)

noncomputable def sharedGaussianCoefficients
    {B T J K : Type*} [DecidableEq B] (c : T → K → ℝ) (R : ℝ) :
    B × T → (B × J) ⊕ (K ⊕ B) → ℝ :=
  fun t => Sum.elim (fun _ => 0)
    (Sum.elim (c t.2) (fun b => if b = t.1 then R else 0))

theorem replicated_gaussian_gram {B T J K : Type*}
    [Fintype B] [Fintype J] [Fintype K] [DecidableEq B]
    (a : T → J → ℝ) (x y : B × T) :
    mixedGram (replicatedGaussianCoefficients (K := K) a)
      (replicatedGaussianCoefficients (K := K) a) x y =
      if x.1 = y.1 then ∑ j, a x.2 j * a y.2 j else 0 := by
  classical
  unfold mixedGram
  simp only [replicatedGaussianCoefficients, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  by_cases h : x.1 = y.1
  · rw [if_pos h]
    simp only [h]
    calc
      _ = ∑ b : B, if b = y.1 then (∑ j, a x.2 j * a y.2 j) else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b = y.1 <;> simp [hb]
      _ = _ := by simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hx : b = x.1
    · have hy : b ≠ y.1 := fun he => h (hx.symm.trans he)
      simp [hx, hy, h]
    · simp [hx]

theorem shared_gaussian_gram {B T J K : Type*}
    [Fintype B] [Fintype J] [Fintype K] [DecidableEq B]
    (c : T → K → ℝ) (R : ℝ) (x y : B × T) :
    mixedGram (sharedGaussianCoefficients (J := J) c R)
      (sharedGaussianCoefficients (J := J) c R) x y =
      (∑ k, c x.2 k * c y.2 k) + (if x.1 = y.1 then R^2 else 0) := by
  classical
  unfold mixedGram
  simp only [sharedGaussianCoefficients, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  congr 1
  by_cases h : x.1 = y.1
  · rw [if_pos h]
    simp only [h]
    calc
      _ = ∑ b : B, if b = y.1 then R^2 else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b = y.1 <;> simp [hb, pow_two]
      _ = _ := by simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hx : b = x.1
    · have hy : b ≠ y.1 := fun he => h (hx.symm.trans he)
      simp [hx, hy, h]
    · simp [hx]

/-- Increment domination for the maximum of independent copies.
Within one label use the given comparison; between distinct labels
the scalar Gaussian term supplies twice the squared radius. -/
theorem replicated_gaussian_increment_domination {B T J K : Type*}
    [Fintype B] [Fintype J] [Fintype K] [DecidableEq B]
    (a : T → J → ℝ) (c : T → K → ℝ) (R : ℝ)
    (ha : ∀ t, (∑ j, (a t j)^2) ≤ R^2)
    (hc : ∀ t t', (∑ j, (a t j-a t' j)^2) ≤
      ∑ k, (c t k-c t' k)^2)
    (x y : B × T) :
    (∑ j : (B × J) ⊕ (K ⊕ B),
      (replicatedGaussianCoefficients a x j -
       replicatedGaussianCoefficients a y j)^2) ≤
    ∑ j : (B × J) ⊕ (K ⊕ B),
      (sharedGaussianCoefficients c R x j -
       sharedGaussianCoefficients c R y j)^2 := by
  let A := replicatedGaussianCoefficients (B := B) (K := K) a
  let C := sharedGaussianCoefficients (B := B) (J := J) c R
  change (∑ j, (A x j-A y j)^2) ≤ ∑ j, (C x j-C y j)^2
  rw [← mixed_gram_increment_square A x y, ← mixed_gram_increment_square C x y]
  dsimp only [A,C]
  simp only [replicated_gaussian_gram, shared_gaussian_gram, eq_self, if_true]
  have hA := mixed_gram_increment_square a x.2 y.2
  have hC := mixed_gram_increment_square c x.2 y.2
  unfold mixedGram at hA hC
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h]
    linarith only [hA,hC,hc x.2 y.2]
  · rw [if_neg h, if_neg h]
    have hax := ha x.2
    have hay := ha y.2
    simp only [pow_two] at hax hay ⊢
    have hn : 0 ≤ ∑ k, (c x.2 k-c y.2 k)^2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    linarith only [hax,hay,hC,hn]

/-- Finite maximum comparison across independent copies. The right
hand side is a shared comparison process plus one scalar per label.
It replaces the concentration/union-bound step for equal-sized blocks. -/
theorem replicated_gaussian_maximum_comparison {B T J K : Type*}
    [Fintype B] [Nonempty B] [Fintype T] [Nonempty T]
    [Fintype J] [Fintype K] [DecidableEq B]
    (a : T → J → ℝ) (c : T → K → ℝ) (R : ℝ)
    (ha : ∀ t, (∑ j, (a t j)^2) ≤ R^2)
    (hc : ∀ t t', (∑ j, (a t j-a t' j)^2) ≤
      ∑ k, (c t k-c t' k)^2)
    (M N : (((B × J) ⊕ (K ⊕ B)) → ℝ) → ℝ)
    (hm : AEStronglyMeasurable M (gaussianProduct ((B × J) ⊕ (K ⊕ B))))
    (hn : AEStronglyMeasurable N (gaussianProduct ((B × J) ⊕ (K ⊕ B))))
    (hM : ∀ ω, ∃ x : B × T,
      M ω = (∑ j, replicatedGaussianCoefficients a x j * ω j) ∧
      ∀ y : B × T, (∑ j, replicatedGaussianCoefficients a y j * ω j) ≤
        ∑ j, replicatedGaussianCoefficients a x j * ω j)
    (hN : ∀ ω, ∃ x : B × T,
      N ω = (∑ j, sharedGaussianCoefficients c R x j * ω j) ∧
      ∀ y : B × T, (∑ j, sharedGaussianCoefficients c R y j * ω j) ≤
        ∑ j, sharedGaussianCoefficients c R x j * ω j) :
    (∫ ω, M ω ∂(gaussianProduct ((B × J) ⊕ (K ⊕ B)))) ≤
      ∫ ω, N ω ∂(gaussianProduct ((B × J) ⊕ (K ⊕ B))) := by
  letI : Nonempty ((B × J) ⊕ (K ⊕ B)) :=
    ⟨Sum.inr (Sum.inr (Classical.choice (inferInstance : Nonempty B)))⟩
  refine gaussian_linear_maximum_comparison_fintype
    (replicatedGaussianCoefficients a) (sharedGaussianCoefficients c R)
    ?_ (replicated_gaussian_increment_domination a c R ha hc) M N hm hn hM hN
  intro x y j
  cases j <;> simp [replicatedGaussianCoefficients, sharedGaussianCoefficients]

#print axioms replicated_gaussian_gram
#print axioms shared_gaussian_gram
#print axioms replicated_gaussian_increment_domination
#print axioms replicated_gaussian_maximum_comparison
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory

/-- The shared comparison process splits exactly into one common
linear process and one scalar standard Gaussian for the block label. -/
theorem shared_gaussian_linear_split {B T J K : Type*}
    [Fintype B] [Fintype J] [Fintype K] [DecidableEq B]
    (c : T → K → ℝ) (R : ℝ) (x : B × T)
    (ω : ((B × J) ⊕ (K ⊕ B)) → ℝ) :
    (∑ j, sharedGaussianCoefficients c R x j * ω j) =
      (∑ k, c x.2 k * ω (Sum.inr (Sum.inl k))) +
        R * ω (Sum.inr (Sum.inr x.1)) := by
  classical
  simp only [sharedGaussianCoefficients, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  congr 1
  simp_rw [ite_mul, zero_mul]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- Estimate the maximum over blocks by the expectation of a single
shared envelope plus the logarithmic cost of the block labels.
This is the substitute for the concentration/union-bound argument
in the U-estimate. -/
theorem replicated_gaussian_maximum_bound {B T J K : Type*}
    [Fintype B] [Nonempty B] [Fintype T] [Nonempty T]
    [Fintype J] [Fintype K] [DecidableEq B]
    (a : T → J → ℝ) (c : T → K → ℝ) (R H : ℝ)
    (hR : 0 ≤ R) (hH : 0 < H)
    (hcard : Real.log (Fintype.card B : ℝ) ≤ H)
    (ha : ∀ t, (∑ j, (a t j)^2) ≤ R^2)
    (hc : ∀ t t', (∑ j, (a t j-a t' j)^2) ≤
      ∑ k, (c t k-c t' k)^2)
    (M N E Q : (((B × J) ⊕ (K ⊕ B)) → ℝ) → ℝ)
    (hm : AEStronglyMeasurable M (gaussianProduct ((B × J) ⊕ (K ⊕ B))))
    (hn : AEStronglyMeasurable N (gaussianProduct ((B × J) ⊕ (K ⊕ B))))
    (hE : Integrable E (gaussianProduct ((B × J) ⊕ (K ⊕ B))))
    (hq : AEStronglyMeasurable Q (gaussianProduct ((B × J) ⊕ (K ⊕ B))))
    (hM : ∀ ω, ∃ x : B × T,
      M ω = (∑ j, replicatedGaussianCoefficients a x j * ω j) ∧
      ∀ y : B × T, (∑ j, replicatedGaussianCoefficients a y j * ω j) ≤
        ∑ j, replicatedGaussianCoefficients a x j * ω j)
    (hN : ∀ ω, ∃ x : B × T,
      N ω = (∑ j, sharedGaussianCoefficients c R x j * ω j) ∧
      ∀ y : B × T, (∑ j, sharedGaussianCoefficients c R y j * ω j) ≤
        ∑ j, sharedGaussianCoefficients c R x j * ω j)
    (hQ : ∀ ω, ∃ b : B, Q ω = ω (Sum.inr (Sum.inr b)))
    (hqmax : ∀ ω (b : B), ω (Sum.inr (Sum.inr b)) ≤ Q ω)
    (henv : ∀ ω t, (∑ k, c t k * ω (Sum.inr (Sum.inl k))) ≤ E ω) :
    (∫ ω, M ω ∂(gaussianProduct ((B × J) ⊕ (K ⊕ B)))) ≤
      (∫ ω, E ω ∂(gaussianProduct ((B × J) ⊕ (K ⊕ B)))) +
      R * Real.sqrt (2*H) := by
  let D := (B × J) ⊕ (K ⊕ B)
  let μ := gaussianProduct D
  let X : B → (D → ℝ) → ℝ := fun b ω => ω (Sum.inr (Sum.inr b))
  have hX : ∀ b, Measure.map (X b) μ = ProbabilityTheory.gaussianReal 0 1 :=
    fun b => gaussian_product_coordinate_law (Sum.inr (Sum.inr b))
  have hQi : Integrable Q μ := gaussian_finite_selector_integrable μ X hX Q hq hQ
  have hNi : Integrable N μ := gaussian_linear_selector_integrable
    (sharedGaussianCoefficients c R) N hn
    (fun ω => ⟨(hN ω).choose, (hN ω).choose_spec.1⟩)
  have hqbound := gaussian_expected_maximum_optimized μ X hX Q hQi hQ H hH hcard
  calc
    _ ≤ ∫ ω, N ω ∂μ :=
      replicated_gaussian_maximum_comparison a c R ha hc M N hm hn hM hN
    _ ≤ ∫ ω, (E ω + R * Q ω) ∂μ := by
      apply integral_mono hNi (hE.add (hQi.const_mul R))
      intro ω
      obtain ⟨x, hx, _⟩ := hN ω
      rw [hx, shared_gaussian_linear_split]
      exact add_le_add (henv ω x.2) (mul_le_mul_of_nonneg_left (hqmax ω x.1) hR)
    _ = (∫ ω, E ω ∂μ) + R * ∫ ω, Q ω ∂μ := by
      rw [integral_add hE (hQi.const_mul R), integral_const_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hqbound hR) _

/-- The squared radius of the bilinear Gaussian coefficient set for a
matrix from a Euclidean unit ball into an l_h space. -/
theorem gaussian_matrix_radius_le_one {I J : Type*}
    [Fintype I] [Fintype J] (x : I → ℝ) (y : J → ℝ)
    (hx : (∑ i, (x i)^2) ≤ 1) (hy : (∑ j, (y j)^2) ≤ 1) :
    (∑ k : I × J, (x k.1 * y k.2)^2) ≤ (1 : ℝ)^2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hy0 : 0 ≤ ∑ j, (y j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith only [mul_le_mul hx hy hy0 (show 0 ≤ (1 : ℝ) by norm_num)]

#print axioms shared_gaussian_linear_split
#print axioms replicated_gaussian_maximum_bound
#print axioms gaussian_matrix_radius_le_one
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Jensen's moment estimate for a coordinate subfamily of a product.
This is applicable to the shared comparison coordinates in the
replicated-matrix argument, without changing the probability space. -/
theorem gaussian_subfamily_lp_bound {D J : Type*}
    [Fintype D] [Fintype J] (e : J → D) (h : ℝ) (hh : 1 ≤ h) :
    Integrable (fun ω : D → ℝ => finiteLp h (fun j => ω (e j)))
      (gaussianProduct D) ∧
    (∫ ω : D → ℝ, finiteLp h (fun j => ω (e j)) ∂(gaussianProduct D)) ≤
      ((Fintype.card J : ℝ) * ∫ x : ℝ, |x|^h ∂(gaussianReal 0 1))^(1/h) := by
  let X : (D → ℝ) → ℝ := fun ω => ∑ j, |ω (e j)|^h
  have hi : Integrable X (gaussianProduct D) :=
    integrable_finset_sum Finset.univ (fun j _ =>
      gaussian_coordinate_abs_rpow_integrable (e j) h (by linarith))
  have h0 : ∀ ω, 0 ≤ X ω := fun ω =>
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  have hr : 0 ≤ 1/h := by positivity
  have hr1 : 1/h ≤ 1 := (div_le_iff₀ (by linarith : 0 < h)).2 (by linarith)
  have hroot := integrable_sublinear_rpow (gaussianProduct D) X hi h0 (1/h) hr hr1
  have hj := (Real.concaveOn_rpow hr hr1).le_map_integral
    (Real.continuous_rpow_const hr).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall h0) hi hroot
  have hm : (∫ ω, X ω ∂(gaussianProduct D)) =
      (Fintype.card J : ℝ) * ∫ x : ℝ, |x|^h ∂(gaussianReal 0 1) := by
    unfold X
    rw [integral_finset_sum Finset.univ (fun j _ =>
      gaussian_coordinate_abs_rpow_integrable (e j) h (by linarith))]
    have hcoord (j : J) :
        (∫ ω : D → ℝ, |ω (e j)|^h ∂(gaussianProduct D)) =
          ∫ x : ℝ, |x|^h ∂(gaussianReal 0 1) := by
      have hmeas : Measurable (fun x : ℝ => |x|^h) := by fun_prop
      have he := integral_map (μ := gaussianProduct D)
        (φ := fun ω : D → ℝ => ω (e j))
        (measurable_pi_apply (e j)).aemeasurable
        (f := fun x : ℝ => |x|^h) hmeas.aestronglyMeasurable
      rw [gaussian_product_coordinate_law (e j)] at he
      exact he.symm
    simp_rw [hcoord]
    simp [nsmul_eq_mul]
  change (∫ ω, (X ω)^(1/h) ∂(gaussianProduct D)) ≤
    (∫ ω, X ω ∂(gaussianProduct D))^(1/h) at hj
  rw [hm] at hj
  exact ⟨hroot,hj⟩

/-- The Euclidean envelope for the first component of the shared
matrix comparison has expected size at most sqrt of its dimension. -/
theorem gaussian_subfamily_norm2_bound {D J : Type*}
    [Fintype D] [Fintype J] (e : J → D) :
    Integrable (fun ω : D → ℝ => norm2 (fun j => ω (e j))) (gaussianProduct D) ∧
    (∫ ω : D → ℝ, norm2 (fun j => ω (e j)) ∂(gaussianProduct D)) ≤
      Real.sqrt (Fintype.card J : ℝ) := by
  have h := gaussian_subfamily_lp_bound e 2 (by norm_num)
  have hm : (∫ x : ℝ, |x|^(2 : ℝ) ∂(gaussianReal 0 1)) = 1 := by
    simpa only [Real.rpow_two, sq_abs] using
      gaussian_second_moment_one (gaussianReal 0 1) (fun x : ℝ => x) (by simp)
  rw [hm,mul_one] at h
  simpa only [finiteLp,norm2,sqNorm,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow] using h

/-- Deterministic envelope for the shared comparison process of a
rectangular Gaussian matrix. Its two terms have the precise dimensions
required in the U-bound, rather than the Frobenius norm of the matrix. -/
theorem gaussian_matrix_shared_envelope {I J : Type*}
    [Fintype I] [Fintype J] (h v : ℝ) (hhv : h.HolderConjugate v)
    (x : I → ℝ) (y : J → ℝ) (g : I → ℝ) (k : J → ℝ)
    (hx : norm2 x ≤ 1) (hy : norm2 y ≤ 1) (hyv : finiteLp v y ≤ 1) :
    norm2 y * (∑ i, x i * g i) + norm2 x * (∑ j, y j * k j) ≤
      norm2 g + finiteLp h k := by
  have hx0 : 0 ≤ norm2 x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ norm2 y := Real.sqrt_nonneg _
  have hg0 : 0 ≤ norm2 g := Real.sqrt_nonneg _
  have hk0 : 0 ≤ finiteLp h k := by unfold finiteLp; positivity
  have h1 : (∑ i, x i*g i) ≤ norm2 x * norm2 g := dot_le_norm2 x g
  have h2 := finite_lp_holder v h hhv.symm y k
  have h3 : norm2 y * (∑ i, x i*g i) ≤ norm2 g := by
    calc
      _ ≤ norm2 y * (norm2 x * norm2 g) := mul_le_mul_of_nonneg_left h1 hy0
      _ ≤ norm2 y * norm2 g :=
        mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hx hg0) hy0
      _ ≤ norm2 g := by simpa using mul_le_mul_of_nonneg_right hy hg0
  have h4 : norm2 x * (∑ j, y j*k j) ≤ finiteLp h k := by
    calc
      _ ≤ norm2 x * (finiteLp v y * finiteLp h k) := mul_le_mul_of_nonneg_left h2 hx0
      _ ≤ norm2 x * finiteLp h k :=
        mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hyv hk0) hx0
      _ ≤ finiteLp h k := by simpa using mul_le_mul_of_nonneg_right hx hk0
  exact add_le_add h3 h4

#print axioms gaussian_subfamily_lp_bound
#print axioms gaussian_subfamily_norm2_bound
#print axioms gaussian_matrix_shared_envelope
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The matrix comparison for the replicated finest blocks in U.
All finite test pairs satisfy the two Euclidean bounds and the dual
l_v bound. The resulting expectation is dimension sharp up to the
logarithmic cost of the number of blocks. -/
theorem gaussian_replicated_matrix_bound {B T I J : Type*}
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype T] [Nonempty T] [Fintype I] [Fintype J]
    (h v H : ℝ) (hh : 1 ≤ h) (hhv : h.HolderConjugate v)
    (hH : 0 < H) (hcard : Real.log (Fintype.card B : ℝ) ≤ H)
    (x : T → I → ℝ) (y : T → J → ℝ)
    (hx : ∀ t, norm2 (x t) ≤ 1)
    (hy : ∀ t, norm2 (y t) ≤ 1)
    (hyv : ∀ t, finiteLp v (y t) ≤ 1)
    (M N Q : (((B × (I × J)) ⊕ ((I ⊕ J) ⊕ B)) → ℝ) → ℝ)
    (hm : AEStronglyMeasurable M (gaussianProduct ((B × (I × J)) ⊕ ((I ⊕ J) ⊕ B))))
    (hn : AEStronglyMeasurable N (gaussianProduct ((B × (I × J)) ⊕ ((I ⊕ J) ⊕ B))))
    (hq : AEStronglyMeasurable Q (gaussianProduct ((B × (I × J)) ⊕ ((I ⊕ J) ⊕ B))))
    (hM : ∀ ω, ∃ k : B × T,
      M ω = (∑ j, replicatedGaussianCoefficients (K := I ⊕ J)
        (fun t (ij : I × J) => x t ij.1 * y t ij.2) k j * ω j) ∧
      ∀ z : B × T, (∑ j, replicatedGaussianCoefficients (K := I ⊕ J)
        (fun t (ij : I × J) => x t ij.1 * y t ij.2) z j * ω j) ≤
      ∑ j, replicatedGaussianCoefficients (K := I ⊕ J)
        (fun t (ij : I × J) => x t ij.1 * y t ij.2) k j * ω j)
    (hN : ∀ ω, ∃ k : B × T,
      N ω = (∑ j, sharedGaussianCoefficients (J := I × J)
        (fun t => Sum.elim (fun i => norm2 (y t) * x t i)
          (fun j => norm2 (x t) * y t j)) 1 k j * ω j) ∧
      ∀ z : B × T, (∑ j, sharedGaussianCoefficients (J := I × J)
        (fun t => Sum.elim (fun i => norm2 (y t) * x t i)
          (fun j => norm2 (x t) * y t j)) 1 z j * ω j) ≤
      ∑ j, sharedGaussianCoefficients (J := I × J)
        (fun t => Sum.elim (fun i => norm2 (y t) * x t i)
          (fun j => norm2 (x t) * y t j)) 1 k j * ω j)
    (hQ : ∀ ω, ∃ b : B, Q ω = ω (Sum.inr (Sum.inr b)))
    (hqmax : ∀ ω (b : B), ω (Sum.inr (Sum.inr b)) ≤ Q ω) :
    (∫ ω, M ω ∂(gaussianProduct ((B × (I × J)) ⊕ ((I ⊕ J) ⊕ B)))) ≤
      Real.sqrt (Fintype.card I : ℝ) +
        ((Fintype.card J : ℝ) * ∫ z : ℝ, |z|^h ∂(gaussianReal 0 1))^(1/h) +
        Real.sqrt (2*H) := by
  let D := (B × (I × J)) ⊕ ((I ⊕ J) ⊕ B)
  let a : T → I × J → ℝ := fun t ij => x t ij.1 * y t ij.2
  let c : T → I ⊕ J → ℝ := fun t =>
    Sum.elim (fun i => norm2 (y t) * x t i) (fun j => norm2 (x t) * y t j)
  let eI : I → D := fun i => Sum.inr (Sum.inl (Sum.inl i))
  let eJ : J → D := fun j => Sum.inr (Sum.inl (Sum.inr j))
  let E : (D → ℝ) → ℝ := fun ω =>
    norm2 (fun i => ω (eI i)) + finiteLp h (fun j => ω (eJ j))
  have hi := gaussian_subfamily_norm2_bound eI
  have hj := gaussian_subfamily_lp_bound eJ h hh
  have hE : Integrable E (gaussianProduct D) := hi.1.add hj.1
  have ha (t : T) : (∑ ij, (a t ij)^2) ≤ (1 : ℝ)^2 := by
    apply gaussian_matrix_radius_le_one
    · have he := norm2_sq (x t)
      unfold sqNorm at he
      have hn0 : 0 ≤ norm2 (x t) := Real.sqrt_nonneg _
      nlinarith [hx t]
    · have he := norm2_sq (y t)
      unfold sqNorm at he
      have hn0 : 0 ≤ norm2 (y t) := Real.sqrt_nonneg _
      nlinarith [hy t]
  have hc (t t' : T) : (∑ ij, (a t ij-a t' ij)^2) ≤
      ∑ k, (c t k-c t' k)^2 := by
    simp only [a,c,Fintype.sum_prod_type,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr]
    exact tensor_increments (x t) (x t') (y t) (y t')
  have henv (ω : D → ℝ) (t : T) :
      (∑ k, c t k * ω (Sum.inr (Sum.inl k))) ≤ E ω := by
    simp only [c,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,E,eI,eJ]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact gaussian_matrix_shared_envelope h v hhv (x t) (y t)
      (fun i => ω (eI i)) (fun j => ω (eJ j)) (hx t) (hy t) (hyv t)
  have hb := replicated_gaussian_maximum_bound a c 1 H
    (by norm_num) hH hcard ha hc M N E Q hm hn hE hq hM hN hQ hqmax henv
  have hEb : (∫ ω, E ω ∂(gaussianProduct D)) ≤
      Real.sqrt (Fintype.card I : ℝ) +
        ((Fintype.card J : ℝ) * ∫ z : ℝ, |z|^h ∂(gaussianReal 0 1))^(1/h) := by
    unfold E
    rw [integral_add hi.1 hj.1]
    exact add_le_add hi.2 hj.2
  rw [one_mul] at hb
  exact hb.trans (add_le_add_right hEb _)

#print axioms gaussian_replicated_matrix_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- Finite Minkowski in the nonnegative power notation used in the
deterministic estimate of U. -/
theorem finite_nonnegative_minkowski_sum {I J : Type*}
    [Fintype I] [Fintype J] (t : ℝ) (ht : 1 ≤ t)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j) :
    (∑ j, (∑ i, a i j)^t)^(1/t) ≤
      ∑ i, (∑ j, (a i j)^t)^(1/t) := by
  classical
  have h (S : Finset I) :
      (∑ j, (∑ i ∈ S, a i j)^t)^(1/t) ≤
        ∑ i ∈ S, (∑ j, (a i j)^t)^(1/t) := by
    induction S using Finset.induction_on with
    | empty =>
      have ht0 : t ≠ 0 := by linarith
      have hroot : 1/t ≠ 0 := div_ne_zero one_ne_zero ht0
      simp [Real.zero_rpow ht0, Real.zero_rpow (inv_ne_zero ht0)]
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      have hm := Real.Lp_add_le_of_nonneg Finset.univ
        (f := a i) (g := fun j => ∑ k ∈ S, a k j) ht
        (fun j _ => ha i j) (fun j _ => Finset.sum_nonneg fun k _ => ha k j)
      exact hm.trans (add_le_add_left ih _)
  exact h Finset.univ

/-- Minkowski on the squares, the first deterministic inequality
following U-first in the manuscript. -/
theorem U_mixed_square_minkowski {I J : Type*}
    [Fintype I] [Fintype J] (h : ℝ) (hh : 2 ≤ h)
    (a : I → J → ℝ) :
    (∑ j, (∑ i, (a i j)^2)^(h/2))^(2/h) ≤
      ∑ i, (∑ j, |a i j|^h)^(2/h) := by
  have hh0 : h ≠ 0 := by linarith
  have ht : 1 ≤ h/2 := by linarith
  have he : 1/(h/2) = 2/h := by field_simp
  have hm := finite_nonnegative_minkowski_sum (h/2) ht
    (fun i j => (a i j)^2) (fun i j => sq_nonneg _)
  rw [he] at hm
  have hp (i : I) (j : J) : ((a i j)^2)^(h/2) = |a i j|^h := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  simp only [hp] at hm
  exact hm

/-- The dimension-free U envelope after summing the levels.
This is the exact mixed square norm appearing in U-first, provided
the individual level estimates have been established. -/
theorem U_mixed_square_bound {I J : Type*}
    [Fintype I] [Fintype J] (h : ℝ) (hh : 2 ≤ h)
    (a : I → J → ℝ) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hlevel : ∀ i, finiteLp h (a i) ≤ b i) :
    (∑ j, (∑ i, (a i j)^2)^(h/2))^(1/h) ≤
      Real.sqrt (∑ i, (b i)^2) := by
  have hh0 : 0 < h := by linarith
  have he := U_mixed_square_minkowski h hh a
  have hpow (i : I) : (∑ j, |a i j|^h)^(2/h) = (finiteLp h (a i))^2 := by
    unfold finiteLp
    rw [← Real.rpow_natCast, ← Real.rpow_mul
      (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1
    push_cast
    ring
  simp only [hpow] at he
  have hsum : (∑ i, (finiteLp h (a i))^2) ≤ ∑ i, (b i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    have hi0 : 0 ≤ finiteLp h (a i) := by unfold finiteLp; positivity
    nlinarith [hlevel i, hb i, mul_nonneg (sub_nonneg.mpr (hlevel i))
      (add_nonneg (hb i) hi0)]
  have h0 : 0 ≤ ∑ j, (∑ i, (a i j)^2)^(h/2) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg _) _
  have hsq : ((∑ j, (∑ i, (a i j)^2)^(h/2))^(1/h))^2 =
      (∑ j, (∑ i, (a i j)^2)^(h/2))^(2/h) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    congr 1
    push_cast
    ring
  have hnonneg : 0 ≤ (∑ j, (∑ i, (a i j)^2)^(h/2))^(1/h) :=
    Real.rpow_nonneg h0 _
  calc
    _ = Real.sqrt (((∑ j, (∑ i, (a i j)^2)^(h/2))^(1/h))^2) :=
      (Real.sqrt_sq hnonneg).symm
    _ ≤ _ := by rw [hsq]; exact Real.sqrt_le_sqrt (he.trans hsum)

#print axioms finite_nonnegative_minkowski_sum
#print axioms U_mixed_square_minkowski
#print axioms U_mixed_square_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- Aggregation of the actual level contributions to U.
The level bounds are the l_(p') masses of the disjoint row families.
This removes the mixed-square norm from the remaining proof
obligation and produces exactly L^(1/p-1/2). -/
theorem U_critical_aggregation {J : Type*} [Fintype J]
    (L : ℕ) (p h : ℝ) (hp : 1 < p) (hp2 : p < 2) (hh : 2 ≤ h)
    (a : Fin L → J → ℝ) (b : Fin L → ℝ)
    (hb : ∀ l, 0 ≤ b l)
    (hlevel : ∀ l, finiteLp h (a l) ≤ b l)
    (hunit : (∑ l, (b l)^(p/(p-1))) ≤ 1) :
    (∑ j, (∑ l, (a l j)^2)^(h/2))^(1/h) ≤
      (L : ℝ)^(1/p-1/2) := by
  let t : ℝ := (p/(p-1))/2
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have ht : 1 ≤ t := by
    dsimp [t]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    apply (le_div_iff₀ hp1).2
    linarith
  have ht0 : 0 < t := by linarith
  have he : 2*t = p/(p-1) := by dsimp [t]; ring
  have hi : 1-t⁻¹ = 2*(1/p-1/2) := by
    dsimp [t]
    field_simp [hp0.ne',hp1.ne']
    ring
  have hholder := Real.inner_le_weight_mul_Lp_of_nonneg
    (Finset.univ : Finset (Fin L)) ht
    (fun _ => (1:ℝ)) (fun l => (b l)^2)
    (fun _ => by norm_num) (fun l => sq_nonneg _)
  have hpow (l : Fin L) : ((b l)^2)^t = (b l)^(p/(p-1)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hb l), he]
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hpow, hi] at hholder
  have hroot : (∑ l, (b l)^(p/(p-1)))^t⁻¹ ≤ 1 := by
    calc
      _ ≤ (1:ℝ)^t⁻¹ := Real.rpow_le_rpow
        (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hb l) _) hunit
        (inv_nonneg.mpr ht0.le)
      _ = _ := Real.one_rpow _
  have hsq : (∑ l, (b l)^2) ≤ (L:ℝ)^(2*(1/p-1/2)) := by
    exact hholder.trans (by
      simpa using mul_le_mul_of_nonneg_left hroot
        (Real.rpow_nonneg (Nat.cast_nonneg L) _))
  have hs : Real.sqrt (∑ l, (b l)^2) ≤ (L:ℝ)^(1/p-1/2) := by
    have H := Real.sqrt_le_sqrt hsq
    simp only [Real.sqrt_eq_rpow] at H
    rw [← Real.rpow_mul (Nat.cast_nonneg L)] at H
    rw [show 2*(1/p-1/2)*(1/2) = 1/p-1/2 by ring] at H
    simpa only [Real.sqrt_eq_rpow] using H
  exact (U_mixed_square_bound h hh a b hb hlevel).trans hs

#print axioms U_critical_aggregation
end Bennett


namespace Bennett
open scoped BigOperators

/-- Cardinality-dependent finite norm comparison, including the
two instances (2,v) and (h,v) needed for an individual U level. -/
theorem finiteLp_cardinal_comparison {J : Type*} [Fintype J]
    (r v : ℝ) (hr : 0 < r) (hrv : r ≤ v) (x : J → ℝ) :
    finiteLp r x ≤ (Fintype.card J : ℝ)^(1/r-1/v) * finiteLp v x := by
  have hv : 0 < v := lt_of_lt_of_le hr hrv
  let t : ℝ := v/r
  have ht : 1 ≤ t := (le_div_iff₀ hr).2 (by simpa using hrv)
  have ht0 : 0 < t := by linarith
  have hrt : r*t = v := by dsimp [t]; field_simp
  have hinv : t⁻¹ = r/v := by dsimp [t]; field_simp
  have hp (j : J) : (|x j|^r)^t = |x j|^v := by
    rw [← Real.rpow_mul (abs_nonneg _), hrt]
  have H := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ ht
    (fun _ : J => (1:ℝ)) (fun j => |x j|^r)
    (fun _ => by norm_num) (fun j => Real.rpow_nonneg (abs_nonneg _) _)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hp] at H
  have hA : 0 ≤ ∑ j, |x j|^r :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ ∑ j, |x j|^v :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  have hC : 0 ≤ (Fintype.card J : ℝ) := by positivity
  have H' := Real.rpow_le_rpow hA H (show 0 ≤ 1/r by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hC, ← Real.rpow_mul hB] at H'
  have h1 : (1-t⁻¹)*(1/r) = 1/r-1/v := by
    rw [hinv, sub_mul, one_mul]
    have e : r/v*(1/r) = 1/v := by field_simp [hr.ne',hv.ne']; ring
    rw [e]
  have h2 : t⁻¹*(1/r) = 1/v := by
    rw [hinv]
    field_simp [hr.ne',hv.ne']; ring
  rw [h1,h2] at H'
  exact H'

/-- Scalar homogeneity in arbitrary finite universes. -/
theorem finiteLp_scale_nonnegative {A : Type*} [Fintype A]
    (h d : ℝ) (hh : 0 < h) (hd : 0 ≤ d) (z : A → ℝ) :
    finiteLp h (fun a => d*z a) = d * finiteLp h z := by
  unfold finiteLp
  simp_rw [abs_mul, abs_of_nonneg hd, Real.mul_rpow hd (abs_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hd _)
    (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hd, show h*(1/h) = 1 by field_simp, Real.rpow_one]

#print axioms finiteLp_scale_nonnegative

/-- A single U level on a product of equally sized blocks. The
mixed block norm incurs only the two cardinality factors from Hölder. -/
theorem U_level_block_norm {G S P : Type*}
    [Fintype G] [Fintype S] [Fintype P]
    (h v c : ℝ) (hh : 2 ≤ h) (hhv : h ≤ v) (hc : 0 ≤ c)
    (y : G → S → ℝ) :
    finiteLp h (fun k : G × P => c * norm2 (y k.1)) ≤
      c * (Fintype.card P : ℝ)^(1/h) *
        (Fintype.card G : ℝ)^(1/h-1/v) *
        (Fintype.card S : ℝ)^(1/2-1/v) *
        finiteLp v (fun k : G × S => y k.1 k.2) := by
  have hh0 : 0 < h := by linarith
  have hv0 : 0 < v := by linarith
  let b : G → ℝ := fun g => finiteLp v (y g)
  have hb (g : G) : 0 ≤ b g := by dsimp [b]; unfold finiteLp; positivity
  let D : ℝ := (Fintype.card S : ℝ)^(1/2-1/v)
  have hD : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hblock (g : G) : norm2 (y g) ≤ D * b g := by
    have H := finiteLp_cardinal_comparison 2 v (by norm_num) (by linarith) (y g)
    simpa only [finiteLp,norm2,sqNorm,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow] using H
  have hrep (z : G → ℝ) :
      finiteLp h (fun k : G × P => z k.1) =
        (Fintype.card P : ℝ)^(1/h) * finiteLp h z := by
    unfold finiteLp
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Finset.sum_nonneg fun g _ =>
      Real.rpow_nonneg (abs_nonneg _) _)
  have hflat : finiteLp v b = finiteLp v (fun k : G × S => y k.1 k.2) := by
    unfold finiteLp
    rw [Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [abs_of_nonneg (hb g)]
    change ((∑ j, |y g j|^v)^(1/v))^v = _
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _),
      show 1/v*v = 1 by field_simp, Real.rpow_one]
  have hm := finiteLp_mono_abs h hh0 (fun g : G => norm2 (y g))
    (fun g => D*b g) (fun g => by
      change |norm2 (y g)| ≤ |D*b g|
      rw [abs_of_nonneg (show 0 ≤ norm2 (y g) from Real.sqrt_nonneg _),
        abs_of_nonneg (mul_nonneg hD (hb g))]
      exact hblock g)
  change finiteLp h (fun g => norm2 (y g)) ≤ finiteLp h (fun g => D*b g) at hm
  have hm' : finiteLp h (fun g : G => norm2 (y g)) ≤ D * finiteLp h b :=
    hm.trans_eq (finiteLp_scale_nonnegative h D hh0 hD b)
  have H := finiteLp_cardinal_comparison h v hh0 hhv b
  rw [hflat] at H
  have heq : finiteLp h (fun k : G × P => c * norm2 (y k.1)) =
      c * ((Fintype.card P : ℝ)^(1/h) * finiteLp h (fun g : G => norm2 (y g))) :=
    (finiteLp_scale_nonnegative h c hh0 hc (fun k : G × P => norm2 (y k.1))).trans
      (congrArg (fun z : ℝ => c*z) (hrep (fun g : G => norm2 (y g))))
  rw [heq]
  calc
    _ ≤ c * ((Fintype.card P : ℝ)^(1/h) * (D * finiteLp h b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm' (by positivity)) hc
    _ ≤ c * ((Fintype.card P : ℝ)^(1/h) *
      (D * ((Fintype.card G : ℝ)^(1/h-1/v) *
        finiteLp v (fun k : G × S => y k.1 k.2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left H hD) (by positivity)) hc
    _ = _ := by dsimp [D]; ring

#print axioms finiteLp_cardinal_comparison
#print axioms U_level_block_norm
end Bennett


namespace Bennett
open scoped BigOperators

/-- The actual partition of the N columns into equal consecutive
blocks is represented by an explicit finite equivalence. -/
def dyadicColumnEquiv (L : ℕ) (l : Fin L) :
    Fin (2^l.val) × Fin (2^(2*L-l.val)) ≃ Fin (2^(2*L)) :=
  finProdFinEquiv.trans (finCongr (dyadic_block_size L l))

theorem dyadicColumnEquiv_owner (L : ℕ) (l : Fin L)
    (k : Fin (2^l.val) × Fin (2^(2*L-l.val))) :
    dyadicOwner L l (dyadicColumnEquiv L l k) = k.1 := by
  apply Fin.ext
  change (k.2.val + 2^(2*L-l.val)*k.1.val) / 2^(2*L-l.val) = k.1.val
  rw [Nat.add_mul_div_left _ _ (by positivity : 0 < (2:ℕ)^(2*L-l.val)),
    Nat.div_eq_of_lt k.2.isLt, zero_add]

/-- The manuscript's actual weight cancels the dimensional factors
in the single-level U estimate. -/
theorem U_dyadic_level_bound (L : ℕ) (p q : ℝ)
    (hp : 1 < p) (hpq : p < q) (hq : q < 2) (l : Fin L)
    (y : Fin (2^l.val) → Fin (dyadicRows L (1/s0 p q) l) → ℝ) :
    finiteLp (s0 p q) (fun i : Fin (2^(2*L)) =>
      dyadicWeight L p (1/r0 p q) (1/s0 p q) l *
        norm2 (y (dyadicOwner L l i))) ≤
    finiteLp (p/(p-1)) (fun k : Fin (2^l.val) ×
      Fin (dyadicRows L (1/s0 p q) l) => y k.1 k.2) := by
  let h := s0 p q
  let v := p/(p-1)
  let σ := 1/h
  let b := 1-1/p
  let d := 1/r0 p q
  let P : ℝ := ((2^(2*L-l.val):ℕ):ℝ)
  let g : ℝ := ((2^l.val:ℕ):ℝ)
  let S : ℝ := (dyadicRows L σ l : ℝ)
  let c := dyadicWeight L p d σ l
  have hh : 2 ≤ h := (s0_gt_two hp hpq hq).le
  have hhv : h ≤ v := (s0_lt_conjugate hp hpq hq).le
  have hp0 : 0 < p := by linarith
  have hv0 : 0 < v := by linarith
  have hb : 1/v = b := by
    dsimp [v,b]
    field_simp [hp0.ne',show p-1 ≠ 0 by linarith]
  have hd : d = σ-b := by
    dsimp [d,σ,b,h]
    linarith [critical_first hp hpq hq]
  have hg : 0 < g := by dsimp [g]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hceil : P^(2*σ) ≤ S := Nat.le_ceil _
  have hS : 0 < S := lt_of_lt_of_le (Real.rpow_pos_of_pos hP _) hceil
  have hc : 0 ≤ c := by
    change 0 ≤ g^(-d)*S^(-1/p)
    positivity
  have hweight : c = g^(-d)*S^(b-1) := by
    change g^(-d)*S^(-1/p) = _
    rw [show b-1 = -1/p by dsimp [b]; ring]
  have hm := U_level_block_norm (G := Fin (2^l.val))
    (S := Fin (dyadicRows L σ l)) (P := Fin (2^(2*L-l.val))) h v c hh hhv hc y
  simp only [Fintype.card_fin] at hm
  change finiteLp h (fun k : Fin (2^l.val) × Fin (2^(2*L-l.val)) =>
      c * norm2 (y k.1)) ≤
    c*P^(1/h)*g^(1/h-1/v)*S^(1/2-1/v) *
      finiteLp v (fun k : Fin (2^l.val) × Fin (dyadicRows L σ l) => y k.1 k.2) at hm
  have hmult : c*P^(1/h)*g^(1/h-1/v)*S^(1/2-1/v) ≤ 1 := by
    rw [hb,hweight]
    exact u_level_multiplier_le_one P S g σ b d hP hS hg hd hceil
  let z : Fin (2^(2*L)) → ℝ := fun i => c*norm2 (y (dyadicOwner L l i))
  have he : finiteLp h (fun k => z (dyadicColumnEquiv L l k)) = finiteLp h z :=
    finiteLp_reindex h (dyadicColumnEquiv L l) z
  simp only [z,dyadicColumnEquiv_owner] at he
  change finiteLp h z ≤ _
  rw [← he]
  exact hm.trans (by
    simpa using mul_le_mul_of_nonneg_right hmult
      (show 0 ≤ finiteLp v (fun k : Fin (2^l.val) × Fin (dyadicRows L σ l) =>
        y k.1 k.2) by unfold finiteLp; positivity))

#print axioms dyadicColumnEquiv_owner
#print axioms U_dyadic_level_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- The complete deterministic mixed-square envelope of U, for the
actual critical dyadic matrix and a unit l_(p') row vector. -/
theorem U_dyadic_mixed_square_bound (L : ℕ) (p q : ℝ)
    (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    (y : CriticalDyadicRow L p q → ℝ)
    (hy : finiteLp (p/(p-1)) y ≤ 1) :
    (∑ i : Fin (2^(2*L)), (∑ l : Fin L,
      (dyadicWeight L p (1/r0 p q) (1/s0 p q) l *
        norm2 (fun k : Fin (dyadicRows L (1/s0 p q) l) =>
          y ⟨l,dyadicOwner L l i,k⟩))^2)^(s0 p q/2))^(1/s0 p q) ≤
      (L:ℝ)^(1/p-1/2) := by
  let v := p/(p-1)
  let h := s0 p q
  let a : Fin L → Fin (2^(2*L)) → ℝ := fun l i =>
    dyadicWeight L p (1/r0 p q) (1/s0 p q) l *
      norm2 (fun k : Fin (dyadicRows L (1/s0 p q) l) =>
        y ⟨l,dyadicOwner L l i,k⟩)
  let b : Fin L → ℝ := fun l =>
    finiteLp v (fun k : Fin (2^l.val) × Fin (dyadicRows L (1/s0 p q) l) =>
      y ⟨l,k⟩)
  have hv : 0 < v := div_pos (by linarith) (by linarith)
  have hb (l : Fin L) : 0 ≤ b l := by
    dsimp [b]
    unfold finiteLp
    positivity
  have hlevel (l : Fin L) : finiteLp h (a l) ≤ b l :=
    U_dyadic_level_bound L p q hp hpq hq l (fun g k => y ⟨l,g,k⟩)
  have hpow (l : Fin L) : (b l)^v =
      ∑ k : Fin (2^l.val) × Fin (dyadicRows L (1/s0 p q) l), |y ⟨l,k⟩|^v := by
    dsimp [b]
    unfold finiteLp
    rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ =>
      Real.rpow_nonneg (abs_nonneg _) _), show 1/v*v = 1 by field_simp,
      Real.rpow_one]
  have hsum : (∑ l, (b l)^v) = ∑ j : CriticalDyadicRow L p q, |y j|^v := by
    simp only [hpow, Fintype.sum_sigma]
  have hy0 : 0 ≤ finiteLp v y := by unfold finiteLp; positivity
  have hunit : (∑ l, (b l)^v) ≤ 1 := by
    rw [hsum]
    have H := Real.rpow_le_rpow hy0 hy hv.le
    unfold finiteLp at H
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (abs_nonneg _) _), show 1/v*v = 1 by field_simp,
      Real.rpow_one, Real.one_rpow] at H
    exact H
  exact U_critical_aggregation L p h hp (lt_trans hpq hq)
    (s0_gt_two hp hpq hq).le a b hb hlevel hunit

#print axioms U_dyadic_mixed_square_bound
end Bennett


namespace Bennett
open scoped BigOperators

noncomputable abbrev ComplexSequenceSpace (p : ℝ) :=
  lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p)

noncomputable def extendRealIntoComplexSequence {n : ℕ} (p : ℝ)
    (x : Fin n → ℝ) : ComplexSequenceSpace p :=
  ∑ k ∈ Finset.range n, lp.single (ENNReal.ofReal p) k
    (if h : k < n then (x ⟨k,h⟩ : ℂ) else 0)

theorem extend_real_complex_norm {n : ℕ} (p : ℝ) (hp : 0 < p)
    (x : Fin n → ℝ) :
    ‖extendRealIntoComplexSequence p x‖ = finiteLp p x := by
  have hreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hpow := lp.norm_sum_single
    (show 0 < (ENNReal.ofReal p).toReal by rw [hreal]; exact hp)
    (fun k : ℕ => if h : k < n then (x ⟨k,h⟩ : ℂ) else 0) (Finset.range n)
  rw [hreal] at hpow
  change ‖extendRealIntoComplexSequence p x‖^p = _ at hpow
  have hsum : (∑ k ∈ Finset.range n,
      ‖if h : k < n then (x ⟨k,h⟩ : ℂ) else 0‖^p) =
      ∑ k : Fin n, |x k|^p := by
    classical
    refine Finset.sum_bij (fun k hk => (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
      (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      exact congrArg Fin.val hab
    · intro k _
      exact ⟨k.val, Finset.mem_range.mpr k.isLt, by cases k; rfl⟩
    · intro k hk
      simp [Finset.mem_range.mp hk, Complex.norm_real, Real.norm_eq_abs]
  rw [hsum] at hpow
  unfold finiteLp
  have he : p*(1/p) = 1 := by field_simp [hp.ne']
  calc
    ‖extendRealIntoComplexSequence p x‖ =
      (‖extendRealIntoComplexSequence p x‖^p)^(1/p) := by
      rw [← Real.rpow_mul (lp.norm_nonneg' (extendRealIntoComplexSequence p x)),
        he, Real.rpow_one]
    _ = _ := by rw [hpow]

theorem extend_real_complex_pairing {n : ℕ} (p : ℝ)
    (x : Fin n → ℝ) (φ : ComplexSequenceSpace p →ₗ[ℂ] ℂ) :
    φ (extendRealIntoComplexSequence p x) =
      ∑ k : Fin n, (x k : ℂ) * φ (lp.single (ENNReal.ofReal p) k.val 1) := by
  unfold extendRealIntoComplexSequence
  classical
  rw [map_sum]
  refine Finset.sum_bij (fun k hk => (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
    (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    exact congrArg Fin.val hab
  · intro k _
    exact ⟨k.val, Finset.mem_range.mpr k.isLt, by cases k; rfl⟩
  · intro k hk
    rw [dif_pos (Finset.mem_range.mp hk)]
    have he : lp.single (E := fun _ : ℕ => ℂ) (ENNReal.ofReal p) k
        (x ⟨k,Finset.mem_range.mp hk⟩ : ℂ) =
        (x ⟨k,Finset.mem_range.mp hk⟩ : ℂ) • lp.single (ENNReal.ofReal p) k 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [he, map_smul, smul_eq_mul]

def complexSequenceInclusion (p q : ℝ) (hpq : p ≤ q)
    (x : ComplexSequenceSpace p) : ComplexSequenceSpace q :=
  ⟨(x : ℕ → ℂ), (lp.memℓp x).of_exponent_ge (ENNReal.ofReal_le_ofReal hpq)⟩

theorem complex_inclusion_extend_real {n : ℕ} (p q : ℝ) (hpq : p ≤ q)
    (x : Fin n → ℝ) :
    complexSequenceInclusion p q hpq (extendRealIntoComplexSequence p x) =
      extendRealIntoComplexSequence q x := by
  apply lp.ext
  simp only [complexSequenceInclusion, extendRealIntoComplexSequence,
    lp.coeFn_sum, lp.coeFn_single]

/-- Only the real and imaginary parts of the finite coordinate restriction
are needed. No representation of the complex infinite-dimensional dual. -/
theorem complex_dual_real_imag_restrictions (p : ℝ) (hp : 1 < p) (M : ℕ)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : ComplexSequenceSpace p →L[ℂ] ℂ) (hφ : ‖φ‖ ≤ 1) :
    finiteLp (p/(p-1))
      (fun k : Fin M => (φ (lp.single (ENNReal.ofReal p) k.val 1)).re) ≤ 1 ∧
    finiteLp (p/(p-1))
      (fun k : Fin M => (φ (lp.single (ENNReal.ofReal p) k.val 1)).im) ≤ 1 := by
  let y : Fin M → ℂ := fun k => φ (lp.single (ENNReal.ofReal p) k.val 1)
  have hconj : p.HolderConjugate (p/(p-1)) :=
    Real.HolderConjugate.conjExponent hp
  have htest (z : Fin M → ℝ) (hz : finiteLp p z ≤ 1) :
      ‖φ (extendRealIntoComplexSequence p z)‖ ≤ 1 := by
    have H := φ.le_opNorm (extendRealIntoComplexSequence p z)
    rw [extend_real_complex_norm p (by linarith : 0 < p)] at H
    exact H.trans (mul_le_one₀ hφ (by unfold finiteLp; positivity) hz)
  constructor
  · apply finite_lp_le_of_unit_pairings _ p hconj.symm
    intro z hz
    have he : (∑ j, (y j).re * z j) =
        (φ (extendRealIntoComplexSequence p z)).re := by
      have hpz : φ (extendRealIntoComplexSequence p z) =
          ∑ j : Fin M, (z j : ℂ) * y j :=
        extend_real_complex_pairing p z φ.toLinearMap
      rw [hpz]
      simp [Complex.mul_re, mul_comm]
    change (∑ j, (y j).re * z j) ≤ 1
    rw [he]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (htest z hz))
  · apply finite_lp_le_of_unit_pairings _ p hconj.symm
    intro z hz
    have he : (∑ j, (y j).im * z j) =
        (φ (extendRealIntoComplexSequence p z)).im := by
      have hpz : φ (extendRealIntoComplexSequence p z) =
          ∑ j : Fin M, (z j : ℂ) * y j :=
        extend_real_complex_pairing p z φ.toLinearMap
      rw [hpz]
      simp [Complex.mul_im, mul_comm]
    change (∑ j, (y j).im * z j) ≤ 1
    rw [he]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (htest z hz))

/-- The actual complex summing property with the manuscript's dual supremum. -/
def ComplexInclusionSummingSup (p q r s : ℝ) (hpq : p ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (x : Fin N → ComplexSequenceSpace p),
      (∑ i, ‖complexSequenceInclusion p q hpq (x i)‖^r)^(1/r) ≤
        C * sSup (Set.range (fun φ : {φ : ComplexSequenceSpace p →L[ℂ] ℂ // ‖φ‖ ≤ 1} =>
          finiteComplexLp s (fun i => φ.val (x i))))

/-- The complex summing inequality implies the real finite matrix inequality
with twice its constant. It suffices to use real columns. -/
theorem complex_summing_implies_uniform_real_finite
    (p q r s : ℝ) (hp : 1 < p) (hpq : p ≤ q) (hs : 1 ≤ s)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hsum : ComplexInclusionSummingSup p q r s hpq) :
    UniformFiniteSumming p q r s := by
  classical
  obtain ⟨C,hC,hbound⟩ := hsum
  refine ⟨2*C, by positivity, ?_⟩
  intro I J _ _ A K _hK hw
  let ei := (Fintype.equivFin I).symm
  let ej := (Fintype.equivFin J).symm
  let B : Fin (Fintype.card J) → Fin (Fintype.card I) → ℝ :=
    fun j i => A (ej j) (ei i)
  let x : Fin (Fintype.card I) → ComplexSequenceSpace p :=
    fun i => extendRealIntoComplexSequence p (fun j => B j i)
  have hBw : MatrixWeakBound p s B K := by
    intro y hy
    let z : J → ℝ := fun j => y (ej.symm j)
    have hz : finiteLp (p/(p-1)) z ≤ 1 := by
      dsimp [z]
      rw [finiteLp_reindex]
      exact hy
    have hh := hw z hz
    have he : (fun i => ∑ j, B j i * y j) =
        (fun i => ∑ j : J, A j (ei i) * z j) := by
      funext i
      dsimp [B]
      calc
        _ = ∑ j : Fin (Fintype.card J), A (ej j) (ei i) * z (ej j) := by
          apply Finset.sum_congr rfl
          intro j _
          simp [z]
        _ = _ := ej.sum_comp (fun j : J => A j (ei i) * z j)
    rw [he]
    exact (le_of_eq (finiteLp_reindex s ei (fun i : I => ∑ j, A j i * z j))).trans hh
  have hweak (φ : ComplexSequenceSpace p →L[ℂ] ℂ) (hφ : ‖φ‖ ≤ 1) :
      finiteComplexLp s (fun i => φ (x i)) ≤ 2*K := by
    let y : Fin (Fintype.card J) → ℂ :=
      fun j => φ (lp.single (ENNReal.ofReal p) j.val 1)
    obtain ⟨hyR,hyI⟩ := complex_dual_real_imag_restrictions p hp _ φ hφ
    let a : Fin (Fintype.card I) → ℝ := fun i => ∑ j, B j i * (y j).re
    let b : Fin (Fintype.card I) → ℝ := fun i => ∑ j, B j i * (y j).im
    have ha : finiteLp s a ≤ K := hBw (fun j => (y j).re) hyR
    have hb : finiteLp s b ≤ K := hBw (fun j => (y j).im) hyI
    have he : (fun i => φ (x i)) = (fun i => (a i : ℂ) + (b i : ℂ)*Complex.I) := by
      funext i
      change φ (extendRealIntoComplexSequence p (fun j => B j i)) = _
      have hpair : φ (extendRealIntoComplexSequence p (fun j => B j i)) =
          ∑ j : Fin (Fintype.card J), (B j i : ℂ) * y j :=
        extend_real_complex_pairing p (fun j => B j i) φ.toLinearMap
      rw [hpair]
      apply Complex.ext
      · simp [a,y,Complex.mul_re]
      · simp [b,y,Complex.mul_im]
    have hbI : finiteComplexLp s (fun i => (b i : ℂ)*Complex.I) = finiteLp s b := by
      simp [finiteComplexLp, finiteLp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [he]
    calc
      _ ≤ finiteComplexLp s (fun i => (a i : ℂ)) +
        finiteComplexLp s (fun i => (b i : ℂ)*Complex.I) :=
          finite_complex_lp_add_le s hs _ _
      _ = finiteLp s a + finiteLp s b := by rw [finite_complex_of_real,hbI]
      _ ≤ 2*K := by linarith
  have hsup : sSup (Set.range (fun φ : {φ : ComplexSequenceSpace p →L[ℂ] ℂ // ‖φ‖ ≤ 1} =>
        finiteComplexLp s (fun i => φ.val (x i)))) ≤ 2*K := by
    apply csSup_le
    · exact ⟨_, ⟨⟨0, by simp⟩, rfl⟩⟩
    · rintro _ ⟨φ,rfl⟩
      exact hweak φ.val φ.property
  have H := (hbound _ x).trans (mul_le_mul_of_nonneg_left hsup hC.le)
  have hnorm (i : Fin (Fintype.card I)) :
      ‖complexSequenceInclusion p q hpq (x i)‖ =
        finiteLp q (fun j => A j (ei i)) := by
    dsimp [x]
    rw [complex_inclusion_extend_real, extend_real_complex_norm q (by linarith : 0 < q)]
    exact finiteLp_reindex q ej (fun j => A j (ei i))
  simp only [hnorm] at H
  rw [ei.sum_comp (fun i => (finiteLp q (fun j => A j i))^r)] at H
  unfold mixedColumnNorm
  calc
    _ ≤ C*(2*K) := H
    _ = (2*C)*K := by ring

/-- The actual complex Bennett endpoint, conditional only on the same real
signed dyadic weak estimate used by the real endpoint theorem. -/
theorem complex_bennett_endpoint_of_dyadic_weak_bound
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (D : ℝ) (hD : 0 < D)
    (hweak : ∀ L : ℕ, 0 < L →
      ∃ ε : Fin (2^(2*L)) → (l : Fin L) →
        Fin (2^l.val) → Fin (dyadicRows L (1/s0 p q) l) → ℝ,
        (∀ i l j k, |ε i l j k| = 1) ∧
        MatrixWeakBound p (s0 p q) (criticalDyadicMatrix L p q ε)
          (D * (L : ℝ)^(1/p-1/2))) :
    ¬ ComplexInclusionSummingSup p q (r0 p q) (s0 p q) hpq.le := by
  intro H
  exact bennett_endpoint_of_dyadic_weak_bound p q hp hpq hq D hD hweak
    (complex_summing_implies_uniform_real_finite p q (r0 p q) (s0 p q)
      hp hpq.le (by linarith [s0_gt_two hp hpq hq]) H)

#print axioms extend_real_complex_norm
#print axioms extend_real_complex_pairing
#print axioms complex_inclusion_extend_real
#print axioms complex_dual_real_imag_restrictions
#print axioms complex_summing_implies_uniform_real_finite
#print axioms complex_bennett_endpoint_of_dyadic_weak_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- Aggregate the decreasing-rearrangement head estimate over the
dyadic levels. The explicit shell mass hypothesis is the unit input
norm, not an additional probabilistic assumption. -/
theorem V_dyadic_head_power_bound (n : ℕ) (s u d : ℝ)
    (hs : 0 < s) (hsu : s < u) (hd : d = 1/s-1/u)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hunit : (∑ j : Fin n, ∑ i : Fin (2^j.val),
      (a (2^j.val+i.val))^u) ≤ 1) :
    (∑ l : Fin n, (2 : ℝ)^(-(l.val : ℝ)*(s*d)) *
      ∑ j : Fin n, if j ≤ l then
        (∑ i : Fin (2^j.val), (a (2^j.val+i.val))^s) else 0) ≤
      (1/(1-(2 : ℝ)^(-(s*d)))) * ((n : ℝ)^d)^s := by
  have hu : 0 < u := lt_trans hs hsu
  have hd0 : 0 < d := by
    rw [hd]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hs hsu)
  obtain ⟨B,hB,hp⟩ := dyadic_shell_norm_exists n u hu a ha
  let A : Fin n → ℝ := fun j =>
    ∑ i : Fin (2^j.val), (a (2^j.val+i.val))^s
  have H := dyadic_head_mass_bound n s d hs hd0 A B hB
    (fun j => dyadic_head_shell_holder n s u d hs hsu hd a ha B hB hp j)
  have hbunit : finiteLp u B ≤ 1 := by
    unfold finiteLp
    simp only [abs_of_nonneg (hB _), hp]
    calc
      _ ≤ (1 : ℝ)^(1/u) := Real.rpow_le_rpow
        (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
          Real.rpow_nonneg (ha _) _) hunit (by positivity)
      _ = _ := Real.one_rpow _
  have hnorm := finiteLp_cardinal_comparison s u hs hsu.le B
  rw [Fintype.card_fin, ← hd] at hnorm
  have hb : finiteLp s B ≤ (n : ℝ)^d :=
    hnorm.trans (by
      simpa using mul_le_mul_of_nonneg_left hbunit
        (Real.rpow_nonneg (Nat.cast_nonneg n) d))
  have hb0 : 0 ≤ finiteLp s B := by unfold finiteLp; positivity
  have hpow := Real.rpow_le_rpow hb0 hb hs.le
  unfold finiteLp at hpow
  simp only [abs_of_nonneg (hB _)] at hpow
  rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
    Real.rpow_nonneg (hB j) _), show 1/s*s = 1 by field_simp,
    Real.rpow_one] at hpow
  obtain ⟨_,hρ⟩ := dyadic_tail_ratio_lt_one (s*d) (mul_pos hs hd0)
  exact H.trans (mul_le_mul_of_nonneg_left hpow
    (div_nonneg zero_le_one (sub_nonneg.mpr hρ.le)))

#print axioms V_dyadic_head_power_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- Finite-test elimination for the signed weak norm. Since the set of
sign assignments is finite, a putative failure of every assignment has
a finite family of bilinear witnesses. Thus it suffices to control
every finite family of tests, with a constant independent of the family.
No compactness, dense net, or limiting supremum is required here. -/
theorem dyadic_weak_bound_of_finite_tests
    (L : ℕ) (p q K : ℝ)
    (hs : 1 < s0 p q)
    (hfinite : ∀ (y : CriticalDyadicSigns L p q → CriticalDyadicRow L p q → ℝ)
      (z : CriticalDyadicSigns L p q → Fin (2^(2*L)) → ℝ),
      (∀ t, finiteLp (p/(p-1)) (y t) ≤ 1) →
      (∀ t, finiteLp (s0 p q/(s0 p q-1)) (z t) ≤ 1) →
      ∃ e : CriticalDyadicSigns L p q, ∀ t : CriticalDyadicSigns L p q,
        (∑ i, ∑ j, criticalDyadicMatrix L p q (realDyadicSigns e) j i *
          y t j * z t i) ≤ K) :
    ∃ e : CriticalDyadicSigns L p q,
      MatrixWeakBound p (s0 p q)
        (criticalDyadicMatrix L p q (realDyadicSigns e)) K := by
  classical
  by_contra hn
  have hconj : (s0 p q).HolderConjugate (s0 p q/(s0 p q-1)) :=
    Real.HolderConjugate.conjExponent hs
  have hbad (e : CriticalDyadicSigns L p q) :
      ∃ (y : CriticalDyadicRow L p q → ℝ) (z : Fin (2^(2*L)) → ℝ),
        finiteLp (p/(p-1)) y ≤ 1 ∧
        finiteLp (s0 p q/(s0 p q-1)) z ≤ 1 ∧
        K < (∑ i, ∑ j, criticalDyadicMatrix L p q (realDyadicSigns e) j i *
          y j * z i) := by
    by_contra! h
    apply hn
    refine ⟨e, matrix_weak_bound_of_bilinear_test p (s0 p q)
      (s0 p q/(s0 p q-1)) K hconj _ ?_⟩
    intro y z hy hz
    exact h y z hy hz
  choose y z hy hz hviol using hbad
  obtain ⟨e,he⟩ := hfinite y z hy hz
  exact (not_lt_of_ge (he e)) (hviol e)

/-- Both endpoint conclusions now follow from the uniform finite-test
estimate. The statement makes the remaining analytic obligation explicit. -/
theorem bennett_both_endpoints_of_finite_tests
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (D : ℝ) (hD : 0 < D)
    (hfinite : ∀ (L : ℕ), 0 < L →
      ∀ (y : CriticalDyadicSigns L p q → CriticalDyadicRow L p q → ℝ)
        (z : CriticalDyadicSigns L p q → Fin (2^(2*L)) → ℝ),
        (∀ t, finiteLp (p/(p-1)) (y t) ≤ 1) →
        (∀ t, finiteLp (s0 p q/(s0 p q-1)) (z t) ≤ 1) →
        ∃ e : CriticalDyadicSigns L p q, ∀ t : CriticalDyadicSigns L p q,
          (∑ i, ∑ j, criticalDyadicMatrix L p q (realDyadicSigns e) j i *
            y t j * z t i) ≤ D*(L:ℝ)^(1/p-1/2)) :
    (¬ RealInclusionSummingSup p q (r0 p q) (s0 p q) hpq.le) ∧
    (¬ ComplexInclusionSummingSup p q (r0 p q) (s0 p q) hpq.le) := by
  have hweak (L : ℕ) (hL : 0 < L) :
      ∃ ε : Fin (2^(2*L)) → (l : Fin L) →
        Fin (2^l.val) → Fin (dyadicRows L (1/s0 p q) l) → ℝ,
        (∀ i l j k, |ε i l j k| = 1) ∧
        MatrixWeakBound p (s0 p q) (criticalDyadicMatrix L p q ε)
          (D*(L:ℝ)^(1/p-1/2)) := by
    obtain ⟨e,he⟩ := dyadic_weak_bound_of_finite_tests L p q _
      (by linarith [s0_gt_two hp hpq hq]) (hfinite L hL)
    exact ⟨realDyadicSigns e, real_dyadic_signs_abs e, he⟩
  exact ⟨real_bennett_endpoint_of_dyadic_weak_bound p q hp hpq hq D hD hweak,
    complex_bennett_endpoint_of_dyadic_weak_bound p q hp hpq hq D hD hweak⟩

#print axioms dyadic_weak_bound_of_finite_tests
#print axioms bennett_both_endpoints_of_finite_tests
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Direct Gaussian-to-sign selection for a finite family of linear
tests. Unlike the general convex functional argument, this uses only
first absolute moments, sign symmetrization and integration of each
individual test. In particular there is no need to prove convexity,
homogeneity or compact attainment of an operator norm. -/
theorem finite_linear_tests_sign_selection {T J : Type*}
    [Fintype T] [Nonempty T] [Fintype J] [DecidableEq J]
    (A : T → J → ℝ) (F : (J → ℝ) → ℝ) (hF : Measurable F)
    (hatt : ∀ ω, ∃ t : T, F ω = ∑ j, A t j * ω j)
    (hmax : ∀ ω t, (∑ j, A t j * ω j) ≤ F ω)
    (K : ℝ) (hK : (∫ ω, F ω ∂(gaussianProduct J)) ≤ K) :
    ∃ e : J → Bool, ∀ t : T, (∑ j, A t j * boolRealSign (e j)) ≤
      K / (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) := by
  classical
  let μ := gaussianProduct J
  let m := ∫ x : ℝ, |x| ∂(gaussianReal 0 1)
  have hm : 0 < m := gaussian_first_abs_moment_pos
  let X : (J → Bool) → (J → ℝ) → J → ℝ :=
    fun e ω j => boolRealSign (e j) * |ω j|
  have hlin (e : J → Bool) (t : T) :
      Integrable (fun ω : J → ℝ => ∑ j, A t j * X e ω j) μ := by
    apply integrable_finset_sum Finset.univ
    intro j _
    have hj := gaussian_coordinate_abs_rpow_integrable j 1 (by norm_num)
    simp only [Real.rpow_one] at hj
    exact (hj.const_mul (boolRealSign (e j))).const_mul (A t j)
  have hmod (e : J → Bool) : Integrable (fun ω => F (X e ω)) μ := by
    have hX : Measurable (X e) := by
      dsimp [X]
      fun_prop
    have hsum : Integrable (fun ω : J → ℝ =>
        ∑ t, ‖∑ j, A t j * X e ω j‖) μ :=
      integrable_finset_sum Finset.univ (fun t _ => (hlin e t).norm)
    apply hsum.mono' (hF.comp hX).aestronglyMeasurable
    filter_upwards with ω
    obtain ⟨t,ht⟩ := hatt (X e ω)
    change ‖F (X e ω)‖ ≤ ∑ t, ‖∑ j, A t j * X e ω j‖
    rw [ht]
    exact Finset.single_le_sum (fun k _ => norm_nonneg (∑ j, A k j * X e ω j))
      (Finset.mem_univ t)
  have hG : Integrable F μ :=
    gaussian_linear_selector_integrable A F hF.aestronglyMeasurable hatt
  let G : (J → Bool) → ℝ := fun e => ∫ ω, F (X e ω) ∂μ
  have hsum : (∑ e, G e) ≤ (Fintype.card (J → Bool) : ℝ)*K := by
    calc
      _ = (Fintype.card (J → Bool) : ℝ)*∫ ω, F ω ∂μ :=
        integrated_sign_symmetrization F hF hmod hG
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)
  obtain ⟨e,he⟩ := exists_le_of_finite_average G K hsum
  refine ⟨e,?_⟩
  intro t
  apply (le_div_iff₀ hm).2
  have hpair : (∫ ω : J → ℝ, ∑ j, A t j * X e ω j ∂μ) =
      (∑ j, A t j * boolRealSign (e j))*m := by
    have hi (j : J) : Integrable (fun ω : J → ℝ => A t j * X e ω j) μ := by
      have hj := gaussian_coordinate_abs_rpow_integrable j 1 (by norm_num)
      simp only [Real.rpow_one] at hj
      exact (hj.const_mul (boolRealSign (e j))).const_mul (A t j)
    rw [integral_finset_sum Finset.univ (fun j _ => hi j), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change (∫ ω : J → ℝ, A t j * (boolRealSign (e j) * |ω j|) ∂μ) = _
    rw [integral_const_mul, integral_const_mul, gaussian_coordinate_first_abs_moment]
    change A t j * (boolRealSign (e j) * m) = _
    ring
  rw [← hpair]
  exact (integral_mono (hlin e t) (hmod e) (fun ω => hmax (X e ω) t)).trans he

#print axioms finite_linear_tests_sign_selection
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The actual maximum of a finite nonempty family of real numbers. -/
noncomputable def finiteTestMaximum {T : Type*} [Fintype T] [Nonempty T]
    (x : T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

theorem finite_test_maximum_le {T : Type*} [Fintype T] [Nonempty T]
    (x : T → ℝ) (K : ℝ) (h : ∀ t, x t ≤ K) :
    finiteTestMaximum x ≤ K := by
  classical
  unfold finiteTestMaximum
  exact Finset.sup'_le _ _ (fun t _ => h t)

theorem le_finite_test_maximum {T : Type*} [Fintype T] [Nonempty T]
    (x : T → ℝ) (t : T) : x t ≤ finiteTestMaximum x := by
  classical
  unfold finiteTestMaximum
  exact Finset.le_sup' x (Finset.mem_univ t)

theorem finite_test_maximum_attained {T : Type*} [Fintype T] [Nonempty T]
    (x : T → ℝ) :
    ∃ t : T, finiteTestMaximum x = x t ∧ ∀ k, x k ≤ x t := by
  classical
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have h (k : T) : x k ≤ x t := ht k (Finset.mem_univ k)
  exact ⟨t, le_antisymm (finite_test_maximum_le x _ h)
    (le_finite_test_maximum x t), h⟩

/-- A finite maximum of measurable real functions is measurable.
The induction avoids any measurability assumptions on maximizing selectors. -/
theorem measurable_finite_test_maximum {T Ω : Type*}
    [Fintype T] [Nonempty T] [MeasurableSpace Ω]
    (f : T → Ω → ℝ) (hf : ∀ t, Measurable (f t)) :
    Measurable (fun ω => finiteTestMaximum (fun t => f t ω)) := by
  classical
  let t₀ : T := Classical.choice inferInstance
  have h (S : Finset T) : Measurable (fun ω =>
      (insert t₀ S).sup' (by simp) (fun t => f t ω)) := by
    induction S using Finset.induction_on with
    | empty => simpa using hf t₀
    | @insert t S _ht ih =>
      by_cases he : t = t₀
      · subst t
        simpa only [Finset.insert_idem] using ih
      · have hset : insert t₀ (insert t S) = insert t (insert t₀ S) := by
          ext k
          simp only [Finset.mem_insert]
          tauto
        have H := (hf t).max ih
        have heq : (fun ω => (insert t₀ (insert t S)).sup' (by simp) (fun k => f k ω)) =
            (fun ω => max (f t ω) ((insert t₀ S).sup' (by simp) (fun k => f k ω))) := by
          funext ω
          calc
            _ = (insert t (insert t₀ S)).sup' (by simp) (fun k => f k ω) := by
              simp only [hset]
            _ = _ := Finset.sup'_insert (by simp : (insert t₀ S).Nonempty) (fun k => f k ω)
        rw [heq]
        exact H
  simpa only [finiteTestMaximum, Finset.insert_eq_of_mem (Finset.mem_univ t₀)] using
    h (Finset.univ : Finset T)

noncomputable def gaussianFiniteTestMaximum {T J : Type*}
    [Fintype T] [Nonempty T] [Fintype J]
    (A : T → J → ℝ) (ω : J → ℝ) : ℝ :=
  finiteTestMaximum (fun t => ∑ j, A t j * ω j)

theorem gaussian_finite_test_maximum_measurable {T J : Type*}
    [Fintype T] [Nonempty T] [Fintype J] (A : T → J → ℝ) :
    Measurable (gaussianFiniteTestMaximum A) := by
  apply measurable_finite_test_maximum
  intro t
  fun_prop

/-- The Gaussian-to-sign transfer without auxiliary maximum hypotheses. -/
theorem gaussian_finite_maximum_sign_selection {T J : Type*}
    [Fintype T] [Nonempty T] [Fintype J] [DecidableEq J]
    (A : T → J → ℝ) (K : ℝ)
    (hK : (∫ ω, gaussianFiniteTestMaximum A ω ∂(gaussianProduct J)) ≤ K) :
    ∃ e : J → Bool, ∀ t : T, (∑ j, A t j * boolRealSign (e j)) ≤
      K / (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) := by
  apply finite_linear_tests_sign_selection A (gaussianFiniteTestMaximum A)
    (gaussian_finite_test_maximum_measurable A) _ _ K hK
  · intro ω
    obtain ⟨t,ht,_⟩ := finite_test_maximum_attained (fun t => ∑ j, A t j * ω j)
    exact ⟨t,ht⟩
  · intro ω t
    exact le_finite_test_maximum (fun k => ∑ j, A k j * ω j) t

/-- The actual finite maxima of the two independent linear processes
satisfy the comparison, with all attainment/measurability discharged. -/
theorem gaussian_finite_maximum_comparison {T J : Type*}
    [Fintype T] [Nonempty T] [Fintype J] [Nonempty J]
    (A B : T → J → ℝ)
    (horth : ∀ t k j, A t j * B k j = 0)
    (hinc : ∀ t k, (∑ j, (A t j-A k j)^2) ≤
      ∑ j, (B t j-B k j)^2) :
    (∫ ω, gaussianFiniteTestMaximum A ω ∂(gaussianProduct J)) ≤
      ∫ ω, gaussianFiniteTestMaximum B ω ∂(gaussianProduct J) := by
  apply gaussian_linear_maximum_comparison_fintype A B horth hinc
    (gaussianFiniteTestMaximum A) (gaussianFiniteTestMaximum B)
    (gaussian_finite_test_maximum_measurable A).aestronglyMeasurable
    (gaussian_finite_test_maximum_measurable B).aestronglyMeasurable
  · intro ω
    exact finite_test_maximum_attained (fun t => ∑ j, A t j * ω j)
  · intro ω
    exact finite_test_maximum_attained (fun t => ∑ j, B t j * ω j)

#print axioms finite_test_maximum_le
#print axioms le_finite_test_maximum
#print axioms finite_test_maximum_attained
#print axioms measurable_finite_test_maximum
#print axioms gaussian_finite_test_maximum_measurable
#print axioms gaussian_finite_maximum_sign_selection
#print axioms gaussian_finite_maximum_comparison
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The rectangular coordinate space of the actual dyadic matrix.
Coefficients outside the support are exactly zero. -/
abbrev CriticalGaussianCoordinate (L : ℕ) (p q : ℝ) :=
  Fin (2^(2*L)) × CriticalDyadicRow L p q

noncomputable def criticalGaussianTest (L : ℕ) (p q : ℝ)
    (y : CriticalDyadicRow L p q → ℝ) (z : Fin (2^(2*L)) → ℝ)
    (k : CriticalGaussianCoordinate L p q) : ℝ :=
  if k.2.2.1 = dyadicOwner L k.2.1 k.1 then
    dyadicWeight L p (1/r0 p q) (1/s0 p q) k.2.1 * y k.2 * z k.1
  else 0

def criticalSignsFromCoordinates (L : ℕ) (p q : ℝ)
    (e : CriticalGaussianCoordinate L p q → Bool) : CriticalDyadicSigns L p q :=
  fun i l j k => e (i, ⟨l, (j,k)⟩)

theorem critical_gaussian_test_sign_identity (L : ℕ) (p q : ℝ)
    (y : CriticalDyadicRow L p q → ℝ) (z : Fin (2^(2*L)) → ℝ)
    (e : CriticalGaussianCoordinate L p q → Bool) :
    (∑ k, criticalGaussianTest L p q y z k * boolRealSign (e k)) =
      ∑ i, ∑ j, criticalDyadicMatrix L p q
        (realDyadicSigns (criticalSignsFromCoordinates L p q e)) j i *
        y j * z i := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases j with ⟨l,g,k⟩
  by_cases hj : g = dyadicOwner L l i
  · subst g
    simp only [criticalGaussianTest, criticalDyadicMatrix, if_true,
      realDyadicSigns, criticalSignsFromCoordinates, boolRealSign]
    ring
  · simp [criticalGaussianTest, criticalDyadicMatrix, hj]

/-- The main endpoint obligation can now be stated solely as a bound
on the expectation of a concrete finite Gaussian maximum. The scalar
first moment is included in the constant; no weak-norm or sign
existence hypothesis remains in this conditional reduction. -/
theorem bennett_both_endpoints_of_gaussian_tests
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (D : ℝ) (hD : 0 < D)
    (hgauss : ∀ (L : ℕ), 0 < L →
      ∀ (y : CriticalDyadicSigns L p q → CriticalDyadicRow L p q → ℝ)
        (z : CriticalDyadicSigns L p q → Fin (2^(2*L)) → ℝ),
        (∀ t, finiteLp (p/(p-1)) (y t) ≤ 1) →
        (∀ t, finiteLp (s0 p q/(s0 p q-1)) (z t) ≤ 1) →
        (∫ ω, gaussianFiniteTestMaximum
          (fun t => criticalGaussianTest L p q (y t) (z t)) ω
          ∂(gaussianProduct (CriticalGaussianCoordinate L p q))) ≤
          (D*(L:ℝ)^(1/p-1/2)) *
          (∫ x : ℝ, |x| ∂(gaussianReal 0 1))) :
    (¬ RealInclusionSummingSup p q (r0 p q) (s0 p q) hpq.le) ∧
    (¬ ComplexInclusionSummingSup p q (r0 p q) (s0 p q) hpq.le) := by
  classical
  apply bennett_both_endpoints_of_finite_tests p q hp hpq hq D hD
  intro L hL y z hy hz
  letI : Nonempty (CriticalDyadicSigns L p q) := ⟨fun _ _ _ _ => false⟩
  let m := ∫ x : ℝ, |x| ∂(gaussianReal 0 1)
  have hm : 0 < m := gaussian_first_abs_moment_pos
  obtain ⟨e,he⟩ := gaussian_finite_maximum_sign_selection
    (fun t => criticalGaussianTest L p q (y t) (z t))
    ((D*(L:ℝ)^(1/p-1/2))*m) (hgauss L hL y z hy hz)
  refine ⟨criticalSignsFromCoordinates L p q e, ?_⟩
  intro t
  rw [← critical_gaussian_test_sign_identity]
  have H := he t
  change _ ≤ ((D*(L:ℝ)^(1/p-1/2))*m)/m at H
  rwa [mul_div_cancel_right₀ _ hm.ne'] at H

#print axioms critical_gaussian_test_sign_identity
#print axioms bennett_both_endpoints_of_gaussian_tests
end Bennett


namespace Bennett
open scoped BigOperators

/-- For 0 < s <= 2, the Euclidean norm on a finite block is
bounded by its l_s norm, without a cardinality factor. -/
theorem V_block_norm2_le_lp {I : Type*} [Fintype I]
    (s : ℝ) (hs : 0 < s) (hs2 : s ≤ 2) (x : I → ℝ) :
    norm2 x ≤ finiteLp s x := by
  let B := finiteLp s x
  have hB : 0 ≤ B := by dsimp [B]; unfold finiteLp; positivity
  have hpow : B^s = ∑ i, |x i|^s := by
    dsimp [B]
    unfold finiteLp
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (abs_nonneg _) _), show 1/s*s = 1 by field_simp,
      Real.rpow_one]
  have hx (i : I) : |x i| ≤ B := by
    have H : |x i|^s ≤ B^s := by
      rw [hpow]
      exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.mem_univ i)
    by_contra! hn
    exact (not_lt_of_ge H) (Real.rpow_lt_rpow hB hn hs)
  have hsum : (∑ i, (x i)^2) ≤ B^2 := by
    calc
      _ = ∑ i, |x i|^s * |x i|^(2-s) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : x i = 0
        · simp [h, Real.zero_rpow hs.ne']
        rw [← Real.rpow_add (abs_pos.mpr h), show s+(2-s) = 2 by ring,
          Real.rpow_two, sq_abs]
      _ ≤ ∑ i, |x i|^s * B^(2-s) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (hx i) (sub_nonneg.mpr hs2))
          (Real.rpow_nonneg (abs_nonneg _) _)
      _ = B^2 := by
        rw [← Finset.sum_mul, ← hpow]
        by_cases h : B = 0
        · simp [h, Real.zero_rpow hs.ne']
        rw [← Real.rpow_add (lt_of_le_of_ne hB (Ne.symm h)),
          show s+(2-s) = 2 by ring, Real.rpow_two]
  have H := Real.sqrt_le_sqrt hsum
  rwa [Real.sqrt_sq hB] at H

set_option maxHeartbeats 1000000 in
/-- The head/tail estimate for an arbitrary rectangular partition.
The head and tail need not be obtained by sorting at this stage.
The proof is independent of the sizes of the individual supports. -/
theorem V_partition_head_tail {G I : Type*} [Fintype G] [Fintype I]
    (s : ℝ) (hs : 1 ≤ s) (hs2 : s ≤ 2)
    (a b : G → I → ℝ) :
    finiteLp s (fun g => norm2 (fun i => a g i + b g i)) ≤
      finiteLp s (fun k : G × I => a k.1 k.2) +
      (Fintype.card G : ℝ)^(1/s-1/2) *
        norm2 (fun k : G × I => b k.1 k.2) := by
  have hs0 : 0 < s := by linarith
  have htri (g : G) :
      norm2 (fun i => a g i+b g i) ≤ norm2 (a g)+norm2 (b g) := by
    have he : (norm2 (fun i => a g i+b g i))^2 =
        (norm2 (a g))^2 + (norm2 (b g))^2 + 2*dot (a g) (b g) := by
      simp only [norm2_sq, sqNorm, dot]
      simp_rw [show ∀ i : I, (a g i+b g i)^2 = (a g i)^2+(b g i)^2+2*(a g i*b g i) by intro i; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have H := dot_le_norm2 (a g) (b g)
    have h₁ : 0 ≤ norm2 (a g) := Real.sqrt_nonneg _
    have h₂ : 0 ≤ norm2 (b g) := Real.sqrt_nonneg _
    have h₃ : 0 ≤ norm2 (fun i => a g i+b g i) := Real.sqrt_nonneg _
    have hsquares : (norm2 (fun i => a g i+b g i))^2 ≤
        (norm2 (a g)+norm2 (b g))^2 := by nlinarith only [he,H]
    by_contra hnot
    have hh := lt_of_not_ge hnot
    have hpos := lt_of_le_of_lt (add_nonneg h₁ h₂) hh
    have hprod := mul_pos (sub_pos.mpr hh)
      (add_pos_of_pos_of_nonneg hpos (add_nonneg h₁ h₂))
    nlinarith only [hprod,hsquares]
  have hmono := finiteLp_mono_abs s hs0
    (fun g => norm2 (fun i => a g i+b g i))
    (fun g => norm2 (a g)+norm2 (b g)) (fun g => by
      change |norm2 (fun i => a g i+b g i)| ≤ |norm2 (a g)+norm2 (b g)|
      rw [abs_of_nonneg (show 0 ≤ norm2 (fun i => a g i+b g i) from Real.sqrt_nonneg _),
        abs_of_nonneg (show 0 ≤ norm2 (a g)+norm2 (b g) from
          add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact htri g)
  have hmink : finiteLp s (fun g => norm2 (a g)+norm2 (b g)) ≤
      finiteLp s (fun g => norm2 (a g)) + finiteLp s (fun g => norm2 (b g)) := by
    unfold finiteLp
    have hA (g : G) : 0 ≤ norm2 (a g) := Real.sqrt_nonneg _
    have hB (g : G) : 0 ≤ norm2 (b g) := Real.sqrt_nonneg _
    simp only [abs_of_nonneg (hA _), abs_of_nonneg (hB _),
      abs_of_nonneg (add_nonneg (hA _) (hB _))]
    exact Real.Lp_add_le_of_nonneg Finset.univ hs
      (fun g _ => hA g) (fun g _ => hB g)
  have hhead : finiteLp s (fun g => norm2 (a g)) ≤
      finiteLp s (fun k : G × I => a k.1 k.2) := by
    have H := finiteLp_mono_abs s hs0 (fun g => norm2 (a g))
      (fun g => finiteLp s (a g)) (fun g => by
        change |norm2 (a g)| ≤ |finiteLp s (a g)|
        rw [abs_of_nonneg (show 0 ≤ norm2 (a g) from Real.sqrt_nonneg _),
          abs_of_nonneg (show 0 ≤ finiteLp s (a g) by unfold finiteLp; positivity)]
        exact V_block_norm2_le_lp s hs0 hs2 (a g))
    refine H.trans_eq ?_
    unfold finiteLp
    rw [Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [abs_of_nonneg (by positivity : 0 ≤ (∑ i, |a g i|^s)^(1/s)),
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (abs_nonneg _) _),
      show 1/s*s = 1 by field_simp, Real.rpow_one]
  have htail : finiteLp s (fun g => norm2 (b g)) ≤
      (Fintype.card G : ℝ)^(1/s-1/2) *
        norm2 (fun k : G × I => b k.1 k.2) := by
    have H := finiteLp_cardinal_comparison s 2 hs0 hs2 (fun g => norm2 (b g))
    have he : finiteLp 2 (fun g => norm2 (b g)) =
        norm2 (fun k : G × I => b k.1 k.2) := by
      unfold finiteLp
      simp only [Real.rpow_two, sq_abs, norm2_sq, sqNorm]
      change (∑ g : G, ∑ i : I, (b g i)^2)^(1/2:ℝ) =
        Real.sqrt (∑ k : G × I, (b k.1 k.2)^2)
      rw [Fintype.sum_prod_type, Real.sqrt_eq_rpow]
    rwa [he] at H
  exact hmono.trans (hmink.trans (add_le_add hhead htail))

#print axioms V_block_norm2_le_lp
#print axioms V_partition_head_tail
end Bennett


namespace Bennett
open scoped BigOperators

/-- Combine the certified shell estimates into the critical V norm.
The head contains all shells through l, and the tail contains the
successive shells starting at 2^(l+1). This choice avoids a missing
boundary coordinate. The final shell count can be chosen as 2L. -/
theorem V_dyadic_shell_combined (n : ℕ) (s u d : ℝ)
    (hs : 1 ≤ s) (hsu : s < u) (hu2 : u < 2)
    (hd : d = 1/s-1/u)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hm : Antitone a)
    (hunit : (∑ j : Fin n, ∑ i : Fin (2^j.val),
      (a (2^j.val+i.val))^u) ≤ 1) :
    let A : Fin n → ℝ := fun l =>
      ((2 : ℝ)^(-(l.val : ℝ)*(s*d)) *
        ∑ j : Fin n, if j ≤ l then
          (∑ i : Fin (2^j.val), (a (2^j.val+i.val))^s) else 0)^(1/s)
    let B : Fin n → ℝ := fun l =>
      (2 : ℝ)^((l.val : ℝ)*(1/u-1/2)) *
        Real.sqrt (∑ j : Fin n, if l ≤ j then
          (∑ i : Fin (2*2^j.val), (a (2*2^j.val+i.val))^2) else 0)
    finiteLp s (fun l => A l + B l) ≤
      ((1/(1-(2 : ℝ)^(-(s*d))))^(1/s) +
        Real.sqrt 2 * (1/(1-(2 : ℝ)^(-(1/u-1/2))))) * (n : ℝ)^d := by
  dsimp only
  let H : Fin n → ℝ := fun l =>
    (2 : ℝ)^(-(l.val : ℝ)*(s*d)) *
      ∑ j : Fin n, if j ≤ l then
        (∑ i : Fin (2^j.val), (a (2^j.val+i.val))^s) else 0
  let A : Fin n → ℝ := fun l => (H l)^(1/s)
  let B : Fin n → ℝ := fun l =>
    (2 : ℝ)^((l.val : ℝ)*(1/u-1/2)) *
      Real.sqrt (∑ j : Fin n, if l ≤ j then
        (∑ i : Fin (2*2^j.val), (a (2*2^j.val+i.val))^2) else 0)
  let C : ℝ := 1/(1-(2 : ℝ)^(-(s*d)))
  let E : ℝ := Real.sqrt 2 * (1/(1-(2 : ℝ)^(-(1/u-1/2))))
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := by linarith
  have hd0 : 0 < d := by
    rw [hd]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hs0 hsu)
  have hδ : 0 < 1/u-1/2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hu0 hu2)
  obtain ⟨_,hρ⟩ := dyadic_tail_ratio_lt_one (s*d) (mul_pos hs0 hd0)
  obtain ⟨_,hτ⟩ := dyadic_tail_ratio_lt_one (1/u-1/2) hδ
  have hC : 0 ≤ C := div_nonneg zero_le_one (sub_nonneg.mpr hρ.le)
  have hE : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg zero_le_one (sub_nonneg.mpr hτ.le))
  have hH (l : Fin n) : 0 ≤ H l := by
    dsimp [H]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha _) _
    · exact le_rfl
  have hA (l : Fin n) : 0 ≤ A l := Real.rpow_nonneg (hH l) _
  have hB (l : Fin n) : 0 ≤ B l := by
    dsimp [B]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hhead : (∑ l, H l) ≤ C*((n : ℝ)^d)^s :=
    V_dyadic_head_power_bound n s u d hs0 hsu hd a ha hunit
  have haLp : finiteLp s A ≤ C^(1/s)*(n : ℝ)^d := by
    have he (l : Fin n) : |A l|^s = H l := by
      rw [abs_of_nonneg (hA l)]
      dsimp [A]
      rw [← Real.rpow_mul (hH l), show 1/s*s = 1 by field_simp, Real.rpow_one]
    unfold finiteLp
    simp only [he]
    calc
      _ ≤ (C*((n : ℝ)^d)^s)^(1/s) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun l _ => hH l) hhead (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)^d),
          show s*(1/s) = 1 by field_simp, Real.rpow_one]
  have htail : (∑ l, (B l)^u) ≤ E^u := by
    have ht := decreasing_dyadic_V_explicit n u (by linarith) hu2 a ha hm
    exact ht.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit
        (Real.rpow_nonneg hE u))
  have hbLp : finiteLp u B ≤ E := by
    unfold finiteLp
    simp only [abs_of_nonneg (hB _)]
    calc
      _ ≤ (E^u)^(1/u) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hB l) _)
          htail (by positivity)
      _ = E := by rw [← Real.rpow_mul hE, show u*(1/u) = 1 by field_simp, Real.rpow_one]
  have hbLs : finiteLp s B ≤ (n : ℝ)^d * E := by
    have ht := finiteLp_cardinal_comparison s u hs0 hsu.le B
    rw [Fintype.card_fin, ← hd] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hbLp (by positivity))
  have hadd : finiteLp s (fun l => A l+B l) ≤ finiteLp s A + finiteLp s B := by
    unfold finiteLp
    simp only [abs_of_nonneg (hA _), abs_of_nonneg (hB _),
      abs_of_nonneg (add_nonneg (hA _) (hB _))]
    exact Real.Lp_add_le_of_nonneg Finset.univ hs
      (fun l _ => hA l) (fun l _ => hB l)
  change finiteLp s (fun l => A l+B l) ≤ (C^(1/s)+E)*(n : ℝ)^d
  calc
    _ ≤ _ := hadd
    _ ≤ C^(1/s)*(n : ℝ)^d + (n : ℝ)^d*E := add_le_add haLp hbLs
    _ = _ := by ring

#print axioms V_dyadic_shell_combined
end Bennett


namespace Bennett
open scoped BigOperators

/-- A decreasing rearrangement of absolute coordinates, using the
finite sorting permutation in Mathlib. Indexing is one-based on Nat
to match the dyadic shells; the zeroth coordinate repeats the first. -/
noncomputable def decreasingCoordinatePerm {N : ℕ} (x : Fin N → ℝ) :
    Equiv.Perm (Fin N) := Tuple.sort (fun i => -|x i|)

noncomputable def decreasingCoordinates {N : ℕ} (x : Fin N → ℝ) (i : ℕ) : ℝ :=
    if h : i-1 < N then |x (decreasingCoordinatePerm x ⟨i-1,h⟩)| else 0

theorem decreasing_coordinates_nonnegative {N : ℕ} (x : Fin N → ℝ) :
    ∀ i, 0 ≤ decreasingCoordinates x i := by
  intro i
  unfold decreasingCoordinates
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem decreasing_coordinates_antitone {N : ℕ} (x : Fin N → ℝ) :
    Antitone (decreasingCoordinates x) := by
  intro i j hij
  unfold decreasingCoordinates
  by_cases hj : j-1 < N
  · have hi : i-1 < N := lt_of_le_of_lt (Nat.sub_le_sub_right hij 1) hj
    rw [dif_pos hi,dif_pos hj]
    have H := Tuple.monotone_sort (fun k : Fin N => -|x k|)
    have hfin : (⟨i-1,hi⟩ : Fin N) ≤ ⟨j-1,hj⟩ := Nat.sub_le_sub_right hij 1
    have hh := H hfin
    change -|x (decreasingCoordinatePerm x ⟨i-1,hi⟩)| ≤
      -|x (decreasingCoordinatePerm x ⟨j-1,hj⟩)| at hh
    linarith
  · rw [dif_neg hj]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl

theorem decreasing_coordinates_at_fin {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    decreasingCoordinates x (i.val+1) = |x (decreasingCoordinatePerm x i)| := by
  unfold decreasingCoordinates
  simp [i.isLt]

theorem decreasing_coordinates_zero_after {N : ℕ} (x : Fin N → ℝ)
    (i : ℕ) (hi : N < i) :
    decreasingCoordinates x i = 0 := by
  unfold decreasingCoordinates
  exact dif_neg (by omega)

theorem decreasing_coordinates_preserve_power {N : ℕ} (x : Fin N → ℝ) (u : ℝ) :
    (∑ i : Fin N, (decreasingCoordinates x (i.val+1))^u) =
      ∑ i : Fin N, |x i|^u := by
  simp only [decreasing_coordinates_at_fin]
  exact Equiv.sum_comp (decreasingCoordinatePerm x) (fun i : Fin N => |x i|^u)

#print axioms decreasing_coordinates_nonnegative
#print axioms decreasing_coordinates_antitone
#print axioms decreasing_coordinates_at_fin
#print axioms decreasing_coordinates_zero_after
#print axioms decreasing_coordinates_preserve_power
end Bennett


namespace Bennett
open scoped BigOperators

/-- The first n one-based dyadic shells cover exactly the coordinates
1,...,2^n-1, with no multiplicity or missing indices. -/
theorem dyadic_shell_sum_range (n : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin n, ∑ i : Fin (2^j.val), f (2^j.val+i.val)) =
      ∑ i ∈ Finset.range (2^n-1), f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin n, ∑ i : Fin (2^j.val), f (2^j.val+i.val)) +
      (∑ i : Fin (2^n), f (2^n+i.val)) = _
    rw [ih, Fin.sum_univ_eq_sum_range (fun i : ℕ => f (2^n+i))]
    have hpow : 0 < (2:ℕ)^n := by positivity
    have he : 2^(n+1)-1 = (2^n-1)+2^n := by
      rw [pow_succ]
      omega
    rw [he, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    omega

/-- The sorted dyadic shells carry at most the original finite unit
mass. This is valid also for zero-extended shells beyond the vector. -/
theorem decreasing_dyadic_shell_unit_mass {N : ℕ}
    (x : Fin N → ℝ) (u : ℝ) (hu : 0 < u) (n : ℕ)
    (hx : finiteLp u x ≤ 1) :
    (∑ j : Fin n, ∑ i : Fin (2^j.val),
      (decreasingCoordinates x (2^j.val+i.val))^u) ≤ 1 := by
  rw [dyadic_shell_sum_range n (fun k => (decreasingCoordinates x k)^u)]
  have hunit : (∑ i : Fin N, |x i|^u) ≤ 1 := by
    have h0 : 0 ≤ finiteLp u x := by unfold finiteLp; positivity
    have H := Real.rpow_le_rpow h0 hx hu.le
    unfold finiteLp at H
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (abs_nonneg _) _), show 1/u*u = 1 by field_simp,
      Real.rpow_one, Real.one_rpow] at H
    exact H
  have hsum : (∑ i ∈ Finset.range N, (decreasingCoordinates x (i+1))^u) ≤ 1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (decreasingCoordinates x (i+1))^u)]
    rw [decreasing_coordinates_preserve_power]
    exact hunit
  by_cases h : 2^n-1 ≤ N
  · exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset.mpr h)
      (fun i _ _ => Real.rpow_nonneg (decreasing_coordinates_nonnegative x _) _)).trans hsum
  · have hN : N ≤ 2^n-1 := by omega
    have he : (∑ i ∈ Finset.range (2^n-1), (decreasingCoordinates x (i+1))^u) =
        ∑ i ∈ Finset.range N, (decreasingCoordinates x (i+1))^u := by
      symm
      apply Finset.sum_subset (Finset.range_subset.mpr hN)
      intro i _ hi
      rw [Finset.mem_range] at hi
      rw [decreasing_coordinates_zero_after x (i+1) (by omega),
        Real.zero_rpow hu.ne']
    rw [he]
    exact hsum

#print axioms dyadic_shell_sum_range
#print axioms decreasing_dyadic_shell_unit_mass
end Bennett


namespace Bennett
open scoped BigOperators

/-- Keep the first m coordinates in decreasing absolute order, but
leave them in their original positions. -/
noncomputable def rearrangedHead {N : ℕ} (x : Fin N → ℝ) (m : ℕ)
    (i : Fin N) : ℝ :=
  if ((decreasingCoordinatePerm x).symm i).val < m then x i else 0

noncomputable def rearrangedTail {N : ℕ} (x : Fin N → ℝ) (m : ℕ)
    (i : Fin N) : ℝ :=
  if ((decreasingCoordinatePerm x).symm i).val < m then 0 else x i

theorem rearranged_head_tail_add {N : ℕ} (x : Fin N → ℝ) (m : ℕ)
    (i : Fin N) :
    rearrangedHead x m i + rearrangedTail x m i = x i := by
  unfold rearrangedHead rearrangedTail
  split_ifs <;> simp

/-- Exact head power mass under the sorting permutation. -/
theorem rearranged_head_power {N : ℕ} (x : Fin N → ℝ) (m : ℕ)
    (s : ℝ) (hs : 0 < s) :
    (∑ i : Fin N, |rearrangedHead x m i|^s) =
      ∑ i : Fin N, if i.val < m then (decreasingCoordinates x (i.val+1))^s else 0 := by
  calc
    _ = ∑ i : Fin N, |rearrangedHead x m (decreasingCoordinatePerm x i)|^s :=
      (Equiv.sum_comp (decreasingCoordinatePerm x) (fun i => |rearrangedHead x m i|^s)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [rearrangedHead, Equiv.symm_apply_apply, decreasing_coordinates_at_fin]
      split_ifs <;> simp [Real.zero_rpow hs.ne']

/-- Exact tail power mass, with the complementary rank condition. -/
theorem rearranged_tail_power {N : ℕ} (x : Fin N → ℝ) (m : ℕ)
    (s : ℝ) (hs : 0 < s) :
    (∑ i : Fin N, |rearrangedTail x m i|^s) =
      ∑ i : Fin N, if i.val < m then 0 else (decreasingCoordinates x (i.val+1))^s := by
  calc
    _ = ∑ i : Fin N, |rearrangedTail x m (decreasingCoordinatePerm x i)|^s :=
      (Equiv.sum_comp (decreasingCoordinatePerm x) (fun i => |rearrangedTail x m i|^s)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [rearrangedTail, Equiv.symm_apply_apply, decreasing_coordinates_at_fin]
      split_ifs <;> simp [Real.zero_rpow hs.ne']

/-- Transfer the partition estimate to the actual sorted head and
tail, independently of where the largest coordinates occur. -/
theorem V_partition_rearranged {G I : Type*} [Fintype G] [Fintype I]
    {N : ℕ} (e : G × I ≃ Fin N) (x : Fin N → ℝ)
    (m : ℕ) (s : ℝ) (hs : 1 ≤ s) (hs2 : s ≤ 2) :
    finiteLp s (fun g => norm2 (fun i => x (e (g,i)))) ≤
      (∑ i : Fin N, if i.val < m then
        (decreasingCoordinates x (i.val+1))^s else 0)^(1/s) +
      (Fintype.card G : ℝ)^(1/s-1/2) *
        Real.sqrt (∑ i : Fin N, if i.val < m then 0 else
          (decreasingCoordinates x (i.val+1))^(2:ℝ)) := by
  let a : G → I → ℝ := fun g i => rearrangedHead x m (e (g,i))
  let b : G → I → ℝ := fun g i => rearrangedTail x m (e (g,i))
  have H := V_partition_head_tail s hs hs2 a b
  have heq : (fun g : G => norm2 (fun i : I => a g i+b g i)) =
      (fun g : G => norm2 (fun i : I => x (e (g,i)))) := by
    funext g
    congr 1
    funext i
    exact rearranged_head_tail_add x m (e (g,i))
  rw [heq] at H
  have hhead : finiteLp s (fun k : G × I => a k.1 k.2) =
      (∑ i : Fin N, if i.val < m then
        (decreasingCoordinates x (i.val+1))^s else 0)^(1/s) := by
    change finiteLp s (fun k : G × I => rearrangedHead x m (e k)) = _
    rw [finiteLp_reindex s e (rearrangedHead x m)]
    unfold finiteLp
    rw [rearranged_head_power x m s (by linarith)]
  have htail : norm2 (fun k : G × I => b k.1 k.2) =
      Real.sqrt (∑ i : Fin N, if i.val < m then 0 else
        (decreasingCoordinates x (i.val+1))^(2:ℝ)) := by
    unfold norm2 sqNorm
    change Real.sqrt (∑ k : G × I, (rearrangedTail x m (e k))^2) = _
    rw [e.sum_comp (fun i : Fin N => (rearrangedTail x m i)^2)]
    have ht := rearranged_tail_power x m 2 (by norm_num)
    simp only [Real.rpow_two, sq_abs] at ht
    rw [ht]
    simp only [Real.rpow_two]
  rwa [hhead,htail] at H

#print axioms rearranged_head_tail_add
#print axioms rearranged_head_power
#print axioms rearranged_tail_power
#print axioms V_partition_rearranged
end Bennett


namespace Bennett
open scoped BigOperators

/-- Masking the shell sum at a given level is the same as masking
the coordinate sum at its last one-based coordinate. -/
theorem dyadic_shell_head_mask (n : ℕ) (l : Fin n) (f : ℕ → ℝ) :
    (∑ j : Fin n, if j ≤ l then
      (∑ i : Fin (2^j.val), f (2^j.val+i.val)) else 0) =
    ∑ k ∈ Finset.range (2^n-1),
      if k < 2^(l.val+1)-1 then f (k+1) else 0 := by
  let F : ℕ → ℝ := fun k => if k ≤ 2^(l.val+1)-1 then f k else 0
  have hpow (j : Fin n) (i : Fin (2^j.val)) :
      2^j.val+i.val ≤ 2^(l.val+1)-1 ↔ j ≤ l := by
    have hj : 0 < (2:ℕ)^j.val := by positivity
    have hl : 0 < (2:ℕ)^(l.val+1) := by positivity
    constructor
    · intro h
      by_contra hn
      have hlt : l.val < j.val := lt_of_not_ge hn
      have H : (2:ℕ)^(l.val+1) ≤ 2^j.val :=
        pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
      omega
    · intro h
      have H : (2:ℕ)^(j.val+1) ≤ 2^(l.val+1) :=
        pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
      rw [pow_succ] at H
      omega
  calc
    _ = ∑ j : Fin n, ∑ i : Fin (2^j.val), F (2^j.val+i.val) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [F, hpow]
      split_ifs <;> simp
    _ = _ := by
      rw [dyadic_shell_sum_range n F]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [F]
      have he : k+1 ≤ 2^(l.val+1)-1 ↔ k < 2^(l.val+1)-1 := by omega
      simp only [he]

/-- The complementary mask is bounded by the tail shells, which run
one shell further than the head and thus include the final coordinate. -/
theorem dyadic_shell_tail_mask_le (n : ℕ) (l : Fin n) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ k ∈ Finset.range (2^n-1),
      if k < 2^(l.val+1)-1 then 0 else f (k+1)) ≤
      ∑ j : Fin n, if l ≤ j then
        (∑ i : Fin (2*2^j.val), f (2*2^j.val+i.val)) else 0 := by
  let F : ℕ → ℝ := fun k => if k ≤ 2^(l.val+1)-1 then 0 else f k
  have hF (k : ℕ) : 0 ≤ F k := by dsimp [F]; split_ifs <;> simp [hf]
  have hzero : ∑ i : Fin (2^0), F (2^0+i.val) = 0 := by
    have hp : 1 ≤ (2:ℕ)^(l.val+1)-1 := by
      have H : (2:ℕ)^1 ≤ 2^(l.val+1) :=
        pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
      norm_num at H
      omega
    simp [F,hp]
  have hsum : (∑ j : Fin (n+1), ∑ i : Fin (2^j.val), F (2^j.val+i.val)) =
      ∑ j : Fin n, if l ≤ j then
        (∑ i : Fin (2*2^j.val), f (2*2^j.val+i.val)) else 0 := by
    rw [Fin.sum_univ_succ]
    change (∑ i : Fin (2^0), F (2^0+i.val)) +
      (∑ j : Fin n, ∑ i : Fin (2^(j.val+1)), F (2^(j.val+1)+i.val)) = _
    rw [hzero,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ, mul_comm (2^j.val) 2]
    have H (i : Fin (2*2^j.val)) :
        2*2^j.val+i.val ≤ 2^(l.val+1)-1 ↔ ¬ l ≤ j := by
      have hj : 0 < (2:ℕ)^j.val := by positivity
      constructor
      · intro hi hjl
        have H : (2:ℕ)^(l.val+1) ≤ 2^(j.val+1) :=
          pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
        rw [pow_succ] at H
        omega
      · intro hn
        have hjl : j.val < l.val := lt_of_not_ge hn
        have H : (2:ℕ)^(j.val+2) ≤ 2^(l.val+1) :=
          pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
        rw [pow_succ, pow_succ] at H
        omega
    simp only [F,H]
    by_cases h : l ≤ j <;> simp [h]
  calc
    _ = ∑ k ∈ Finset.range (2^n-1), F (k+1) := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp [F]
      have he : k+1 ≤ 2^(l.val+1)-1 ↔ k < 2^(l.val+1)-1 := by omega
      simp only [he]
    _ ≤ ∑ k ∈ Finset.range (2^(n+1)-1), F (k+1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · apply Finset.range_subset.mpr
        have H : (2:ℕ)^n ≤ 2^(n+1) :=
          pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
        omega
      · intro k _ _
        exact hF _
    _ = _ := by rw [← dyadic_shell_sum_range (n+1) F,hsum]

#print axioms dyadic_shell_head_mask
#print axioms dyadic_shell_tail_mask_le
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Independent Gaussian coordinate projections preserve the joint
standard product law. This permits working on the common ambient
Gaussian space without additional changes of variables for each block. -/
theorem gaussian_subfamily_preserves_product {D J : Type*}
    [Fintype D] [Fintype J] (e : J → D) (he : Function.Injective e) :
    MeasurePreserving (fun ω : D → ℝ => fun j : J => ω (e j))
      (gaussianProduct D) (gaussianProduct J) := by
  have hm (j : J) : Measurable (fun ω : D → ℝ => ω (e j)) :=
    measurable_pi_apply (e j)
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  have hi := (gaussian_product_independent (ι := D)).precomp he
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j => (hm j).aemeasurable)).1 hi
  have hcoord (j : J) : Measure.map (fun ω : D → ℝ => ω (e j))
      (gaussianProduct D) = gaussianReal 0 1 := gaussian_product_coordinate_law (e j)
  simp_rw [hcoord] at hmap
  exact hmap

/-- Actual finite Gaussian maxima depend only on the injectively
selected coordinates, not on the size of the ambient product. -/
theorem gaussian_finite_maximum_subfamily {D J T : Type*}
    [Fintype D] [Fintype J] [Fintype T] [Nonempty T]
    (e : J → D) (he : Function.Injective e) (A : T → J → ℝ) :
    (∫ ω : D → ℝ, gaussianFiniteTestMaximum A (fun j => ω (e j))
      ∂(gaussianProduct D)) =
      ∫ ω : J → ℝ, gaussianFiniteTestMaximum A ω ∂(gaussianProduct J) := by
  have h := gaussian_subfamily_preserves_product e he
  have hm := gaussian_finite_test_maximum_measurable A
  have H := integral_map (μ := gaussianProduct D)
    (φ := fun ω : D → ℝ => fun j : J => ω (e j))
    h.measurable.aemeasurable (f := gaussianFiniteTestMaximum A)
    (by rw [h.map_eq]; exact hm.aestronglyMeasurable)
  rw [h.map_eq] at H
  exact H.symm

/-- Work directly with the two actual finite maxima in the block
comparison. There are no remaining assumptions about selectors or
integrability of the maxima. Only the pointwise U and V bounds remain. -/
theorem gaussian_actual_block_maximum_le_envelopes
    {T C : Type*} [Fintype T] [Nonempty T] [Fintype C]
    {I J : C → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    [Nonempty (GaussianBlockIndex I J)]
    (c : C → ℝ) (v : T → (b : C) → I b → ℝ)
    (w : T → (b : C) → J b → ℝ)
    (U V : (GaussianBlockIndex I J → ℝ) → ℝ)
    (hU : Integrable U (gaussianProduct (GaussianBlockIndex I J)))
    (hV : Integrable V (gaussianProduct (GaussianBlockIndex I J)))
    (hu : ∀ ω k, (∑ b, c b * norm2 (w k b) *
        ∑ i, v k b i * ω (Sum.inr (Sum.inl ⟨b,i⟩))) ≤ U ω)
    (hv : ∀ ω k, (∑ b, c b * norm2 (v k b) *
        ∑ j, w k b j * ω (Sum.inr (Sum.inr ⟨b,j⟩))) ≤ V ω) :
    (∫ ω, gaussianFiniteTestMaximum
      (fun t => tensorCoefficients c (v t) (w t)) ω
      ∂(gaussianProduct (Σ b, I b × J b))) ≤
      (∫ ω, U ω ∂(gaussianProduct (GaussianBlockIndex I J))) +
      ∫ ω, V ω ∂(gaussianProduct (GaussianBlockIndex I J)) := by
  classical
  let D := GaussianBlockIndex I J
  let A : T → D → ℝ := fun t =>
    Sum.elim (tensorCoefficients c (v t) (w t)) (fun _ => 0)
  let B : T → D → ℝ := fun t =>
    Sum.elim (fun _ => 0) (comparisonCoefficients c (v t) (w t))
  let M := gaussianFiniteTestMaximum A
  let N := gaussianFiniteTestMaximum B
  have hm := gaussian_finite_test_maximum_measurable A
  have hn := gaussian_finite_test_maximum_measurable B
  have hatt (ω : D → ℝ) : ∃ t : T, N ω = ∑ j, B t j * ω j :=
    let ⟨t,ht,_⟩ := finite_test_maximum_attained (fun t => ∑ j, B t j * ω j)
    ⟨t,ht⟩
  have hNi : Integrable N (gaussianProduct D) :=
    gaussian_linear_selector_integrable B N hn.aestronglyMeasurable hatt
  have H := gaussian_block_maximum_le_envelopes c v w M N U V
    hm.aestronglyMeasurable hNi hU hV
    (fun ω => by
      have h := finite_test_maximum_attained (fun t => ∑ j, A t j * ω j)
      simpa only [M, gaussianFiniteTestMaximum, A, D, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero] using h)
    (fun ω => by
      have h := finite_test_maximum_attained (fun t => ∑ j, B t j * ω j)
      simpa only [N, gaussianFiniteTestMaximum, B, D, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add] using h)
    hu hv
  have hM (ω : D → ℝ) :
      M ω = gaussianFiniteTestMaximum
        (fun t => tensorCoefficients c (v t) (w t))
        (fun j => ω (Sum.inl j)) := by
    unfold M gaussianFiniteTestMaximum
    congr 1
    funext t
    simp only [A, D, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, add_zero]
  have hEq : (∫ ω, M ω ∂(gaussianProduct D)) =
      ∫ ω, gaussianFiniteTestMaximum
        (fun t => tensorCoefficients c (v t) (w t)) ω
        ∂(gaussianProduct (Σ b, I b × J b)) := by
    calc
      _ = ∫ ω : D → ℝ, gaussianFiniteTestMaximum
          (fun t => tensorCoefficients c (v t) (w t))
          (fun j => ω (Sum.inl j)) ∂(gaussianProduct D) := by
        apply integral_congr_ae
        filter_upwards with ω
        exact hM ω
      _ = _ := gaussian_finite_maximum_subfamily Sum.inl Sum.inl_injective _
  rw [hEq] at H
  exact H

#print axioms gaussian_subfamily_preserves_product
#print axioms gaussian_finite_maximum_subfamily
#print axioms gaussian_actual_block_maximum_le_envelopes
end Bennett


namespace Bennett
open scoped BigOperators

set_option maxHeartbeats 1500000 in
/-- The actual deterministic V envelope on the nested dyadic
partitions of the manuscript. The harmless extra shell in n=2L+1
covers the final coordinate, and avoids a separate boundary case. -/
theorem V_actual_dyadic_bound (L : ℕ) (p q : ℝ)
    (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    (x : Fin (2^(2*L)) → ℝ)
    (hx : finiteLp (s0 p q/(s0 p q-1)) x ≤ 1) :
    let u := s0 p q/(s0 p q-1)
    let d := 1/r0 p q
    finiteLp p (fun l : Fin L =>
      ((2^l.val : ℕ):ℝ)^(-d) *
      finiteLp p (fun g : Fin (2^l.val) =>
        norm2 (fun i : Fin (2^(2*L-l.val)) =>
          x (dyadicColumnEquiv L l (g,i))))) ≤
      ((1/(1-(2 : ℝ)^(-(p*d))))^(1/p) +
        Real.sqrt 2 * (1/(1-(2 : ℝ)^(-(1/u-1/2))))) *
          ((2*L+1 : ℕ):ℝ)^d := by
  dsimp only
  let u := s0 p q/(s0 p q-1)
  let d := 1/r0 p q
  let n := 2*L+1
  let a := decreasingCoordinates x
  obtain ⟨hu1,hu2,hpu,hd,_⟩ := critical_gaussian_exponent_relations p q hp hpq hq
  change 1 < u at hu1
  change u < 2 at hu2
  change p < u at hpu
  change d = 1/p-1/u at hd
  have hp0 : 0 < p := by linarith
  have ha : ∀ k, 0 ≤ a k := decreasing_coordinates_nonnegative x
  have hm : Antitone a := decreasing_coordinates_antitone x
  have hmass := decreasing_dyadic_shell_unit_mass x u (by linarith) n hx
  have H := V_dyadic_shell_combined n p u d hp.le hpu hu2 hd a ha hm hmass
  let A : Fin n → ℝ := fun l =>
    ((2 : ℝ)^(-(l.val : ℝ)*(p*d)) *
      ∑ j : Fin n, if j ≤ l then
        (∑ i : Fin (2^j.val), (a (2^j.val+i.val))^p) else 0)^(1/p)
  let B : Fin n → ℝ := fun l =>
    (2 : ℝ)^((l.val : ℝ)*(1/u-1/2)) *
      Real.sqrt (∑ j : Fin n, if l ≤ j then
        (∑ i : Fin (2*2^j.val), (a (2*2^j.val+i.val))^2) else 0)
  let W : Fin L → ℝ := fun l =>
    ((2^l.val : ℕ):ℝ)^(-d) *
      finiteLp p (fun g : Fin (2^l.val) =>
        norm2 (fun i : Fin (2^(2*L-l.val)) =>
          x (dyadicColumnEquiv L l (g,i))))
  let E : Fin L → Fin n := Fin.castLE (by dsimp [n]; omega)
  have hN : 2^(2*L) ≤ 2^n-1 := by
    dsimp [n]
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^(2*L) := by positivity
    omega
  have hA (l : Fin n) : 0 ≤ A l := by
    dsimp [A]
    apply Real.rpow_nonneg
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha _) _
    · exact le_rfl
  have hB (l : Fin n) : 0 ≤ B l := by dsimp [B]; positivity
  have hW (l : Fin L) : 0 ≤ W l := by dsimp [W]; unfold finiteLp; positivity
  have hpoint (l : Fin L) : W l ≤ A (E l)+B (E l) := by
    let k := E l
    let m := 2^(k.val+1)-1
    let g : ℝ := (2:ℝ)^l.val
    let X : ℝ := ∑ j : Fin n, if j ≤ k then
      (∑ i : Fin (2^j.val), (a (2^j.val+i.val))^p) else 0
    let Y : ℝ := ∑ j : Fin n, if k ≤ j then
      (∑ i : Fin (2*2^j.val), (a (2*2^j.val+i.val))^2) else 0
    have hg : 0 < g := by dsimp [g]; positivity
    have hX : 0 ≤ X := by
      dsimp [X]
      apply Finset.sum_nonneg
      intro j _
      split_ifs
      · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha _) _
      · exact le_rfl
    have hY : 0 ≤ Y := by
      dsimp [Y]
      apply Finset.sum_nonneg
      intro j _
      split_ifs
      · exact Finset.sum_nonneg fun i _ => sq_nonneg _
      · exact le_rfl
    have hhead : (∑ i : Fin (2^(2*L)), if i.val < m then
        (a (i.val+1))^p else 0) ≤ X := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then (a (i+1))^p else 0)]
      dsimp [X,m]
      rw [dyadic_shell_head_mask n k (fun i => (a i)^p)]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.mpr hN)
      intro i _ _
      split_ifs
      · exact Real.rpow_nonneg (ha _) _
      · exact le_rfl
    have htail : (∑ i : Fin (2^(2*L)), if i.val < m then 0 else
        (a (i.val+1))^(2:ℝ)) ≤ Y := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then 0 else (a (i+1))^(2:ℝ))]
      simp only [Real.rpow_two]
      apply le_trans ?_ (dyadic_shell_tail_mask_le n k (fun i => (a i)^2)
        (fun i => sq_nonneg _))
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.mpr hN)
      intro i _ _
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    have hpart := V_partition_rearranged (dyadicColumnEquiv L l) x m p hp.le
      (by linarith)
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hpart
    change finiteLp p (fun j : Fin (2^l.val) =>
      norm2 (fun i => x (dyadicColumnEquiv L l (j,i)))) ≤
      _ + g^(1/p-1/2)*_ at hpart
    have hhead0 : 0 ≤ ∑ i : Fin (2^(2*L)), if i.val < m then
        (a (i.val+1))^p else 0 := by
      apply Finset.sum_nonneg
      intro i _
      split_ifs
      · exact Real.rpow_nonneg (ha _) _
      · exact le_rfl
    have hp' := hpart.trans (add_le_add
      (Real.rpow_le_rpow hhead0 hhead (by positivity))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail) (Real.rpow_nonneg hg.le _)))
    have hcast : ((2^l.val : ℕ):ℝ) = g := by dsimp [g]; norm_num
    have hAeq : A k = g^(-d)*X^(1/p) := by
      change ((2:ℝ)^(-(k.val:ℝ)*(p*d))*X)^(1/p) = _
      rw [Real.mul_rpow (by positivity) hX, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      dsimp [g,k,E]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      congr 2
      field_simp
      ring
    have hBeq : B k = g^(-d)*g^(1/p-1/2)*Real.sqrt Y := by
      change (2:ℝ)^((k.val:ℝ)*(1/u-1/2))*Real.sqrt Y = _
      rw [← Real.rpow_add hg, hd]
      dsimp [g,k,E]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      congr 2
      ring
    change W l ≤ A k+B k
    unfold W
    rw [hcast,hAeq,hBeq]
    calc
      _ ≤ g^(-d)*(X^(1/p)+g^(1/p-1/2)*Real.sqrt Y) :=
        mul_le_mul_of_nonneg_left hp' (Real.rpow_nonneg hg.le _)
      _ = _ := by ring
  have hmono : finiteLp p W ≤ finiteLp p (fun l => A (E l)+B (E l)) :=
    finiteLp_mono_abs p hp0 W _ (fun l => by
      rw [abs_of_nonneg (hW l),abs_of_nonneg (add_nonneg (hA _) (hB _))]
      exact hpoint l)
  have hrestrict : finiteLp p (fun l => A (E l)+B (E l)) ≤
      finiteLp p (fun l => A l+B l) := by
    unfold finiteLp
    apply Real.rpow_le_rpow
    · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
    · classical
      calc
        _ = ∑ k ∈ Finset.univ.image E, |A k+B k|^p := by
          rw [Finset.sum_image]
          intro i _ j _ hij
          apply Fin.ext
          exact congrArg (fun k : Fin n => k.val) hij
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _)
          (fun k _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    · positivity
  exact hmono.trans (hrestrict.trans H)

#print axioms V_actual_dyadic_bound
end Bennett


namespace Bennett
open scoped BigOperators

/-- The V process is bounded by the weighted block norm times a
common bound on the normalized Gaussian row norms. This uses the
row-ball constraint exactly once, by Holder over the whole row set. -/
theorem V_weighted_row_envelope {C : Type*} [Fintype C]
    {I J : C → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
    (p : ℝ) (hp : 1 < p)
    (a c : C → ℝ) (ha : ∀ b, 0 ≤ a b) (hc : ∀ b, 0 ≤ c b)
    (z : (b : C) → I b → ℝ)
    (y G : (b : C) → J b → ℝ)
    (hy : finiteLp (p/(p-1)) (fun k : Σ b, J b => y k.1 k.2) ≤ 1)
    (M : ℝ) (hM : 0 ≤ M)
    (hG : ∀ b, c b * finiteLp p (G b) ≤ M*a b) :
    (∑ b, c b * norm2 (z b) * ∑ j, y b j * G b j) ≤
      M * finiteLp p (fun b => a b * norm2 (z b)) := by
  let v := p/(p-1)
  have hp0 : 0 < p := by linarith
  have hpv : p.HolderConjugate v := Real.HolderConjugate.conjExponent hp
  have hv0 : 0 < v := hpv.symm.pos
  let X : C → ℝ := fun b => a b * norm2 (z b)
  let Y : C → ℝ := fun b => finiteLp v (y b)
  have hX (b : C) : 0 ≤ X b := mul_nonneg (ha b) (Real.sqrt_nonneg _)
  have hY (b : C) : 0 ≤ Y b := by dsimp [Y]; unfold finiteLp; positivity
  have hflat : finiteLp v Y =
      finiteLp v (fun k : Σ b, J b => y k.1 k.2) := by
    unfold finiteLp
    rw [Fintype.sum_sigma]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [abs_of_nonneg (hY b)]
    change ((∑ j, |y b j|^v)^(1/v))^v = _
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (abs_nonneg _) _),
      show 1/v*v = 1 by field_simp, Real.rpow_one]
  have hunit : finiteLp v Y ≤ 1 := hflat.trans_le hy
  have hsum : (∑ b, X b * Y b) ≤ finiteLp p X :=
    (finite_lp_holder p v hpv X Y).trans (by
      simpa using mul_le_mul_of_nonneg_left hunit
        (show 0 ≤ finiteLp p X by unfold finiteLp; positivity))
  calc
    _ ≤ ∑ b, c b * norm2 (z b) * (Y b * finiteLp p (G b)) := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left
        (finite_lp_holder v p hpv.symm (y b) (G b))
        (mul_nonneg (hc b) (Real.sqrt_nonneg _))
    _ ≤ ∑ b, M * (X b * Y b) := by
      apply Finset.sum_le_sum
      intro b _
      calc
        _ = (c b * finiteLp p (G b)) * (norm2 (z b) * Y b) := by ring
        _ ≤ (M*a b) * (norm2 (z b) * Y b) :=
          mul_le_mul_of_nonneg_right (hG b) (mul_nonneg (Real.sqrt_nonneg _) (hY b))
        _ = _ := by dsimp [X]; ring
    _ = M * ∑ b, X b * Y b := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hM

#print axioms V_weighted_row_envelope
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Supported tensor coordinates of the actual critical matrix. -/
abbrev CriticalBlock (L : ℕ) := Σ l : Fin L, Fin (2^l.val)
abbrev CriticalBlockColumn (L : ℕ) (b : CriticalBlock L) :=
  Fin (2^(2*L-b.1.val))
abbrev CriticalBlockRow (L : ℕ) (p q : ℝ) (b : CriticalBlock L) :=
  Fin (dyadicRows L (1/s0 p q) b.1)
abbrev CriticalSupportedCoordinate (L : ℕ) (p q : ℝ) :=
  Σ b : CriticalBlock L, CriticalBlockColumn L b × CriticalBlockRow L p q b

def criticalSupportedEmbed (L : ℕ) (p q : ℝ)
    (k : CriticalSupportedCoordinate L p q) : CriticalGaussianCoordinate L p q :=
  (dyadicColumnEquiv L k.1.1 (k.1.2,k.2.1), ⟨k.1.1,(k.1.2,k.2.2)⟩)

def criticalSupportedRetract (L : ℕ) (p q : ℝ)
    (k : CriticalGaussianCoordinate L p q) : CriticalSupportedCoordinate L p q :=
  ⟨⟨k.2.1,k.2.2.1⟩, ((dyadicColumnEquiv L k.2.1).symm k.1).2,k.2.2.2⟩

theorem critical_supported_embed_injective (L : ℕ) (p q : ℝ) :
    Function.Injective (criticalSupportedEmbed L p q) := by
  apply Function.LeftInverse.injective (g := criticalSupportedRetract L p q)
  intro k
  rcases k with ⟨⟨l,g⟩,i,j⟩
  simp [criticalSupportedEmbed,criticalSupportedRetract]

noncomputable def criticalSupportedTensor (L : ℕ) (p q : ℝ)
    (y : CriticalDyadicRow L p q → ℝ) (z : Fin (2^(2*L)) → ℝ) :
    CriticalSupportedCoordinate L p q → ℝ :=
  tensorCoefficients
    (fun b : CriticalBlock L => dyadicWeight L p (1/r0 p q) (1/s0 p q) b.1)
    (fun b i => z (dyadicColumnEquiv L b.1 (b.2,i)))
    (fun b j => y ⟨b.1,(b.2,j)⟩)

/-- The rectangular Gaussian linear form is exactly the supported
tensor form evaluated on the injectively selected coordinates. -/
theorem critical_supported_linear_identity (L : ℕ) (p q : ℝ)
    (y : CriticalDyadicRow L p q → ℝ) (z : Fin (2^(2*L)) → ℝ)
    (ω : CriticalGaussianCoordinate L p q → ℝ) :
    (∑ k, criticalGaussianTest L p q y z k * ω k) =
      ∑ k, criticalSupportedTensor L p q y z k * ω (criticalSupportedEmbed L p q k) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro g _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let e := dyadicColumnEquiv L l
  rw [← e.sum_comp (fun i : Fin (2^(2*L)) =>
    criticalGaussianTest L p q y z (i,⟨l,(g,j)⟩) * ω (i,⟨l,(g,j)⟩))]
  rw [Fintype.sum_prod_type]
  simp only [e, criticalGaussianTest, dyadicColumnEquiv_owner]
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single g]
  · simp only [if_pos rfl, if_true, criticalSupportedTensor, tensorCoefficients,
      criticalSupportedEmbed]; ring
  · intro g' _ hg'
    have hne : g ≠ g' := Ne.symm hg'
    simp [hne]
  · simp

/-- No Gaussian coordinates are lost or duplicated by passing to the
supported tensors, including at the level of expected finite maxima. -/
theorem critical_supported_maximum_identity {T : Type*}
    [Fintype T] [Nonempty T] (L : ℕ) (p q : ℝ)
    (y : T → CriticalDyadicRow L p q → ℝ)
    (z : T → Fin (2^(2*L)) → ℝ) :
    (∫ ω, gaussianFiniteTestMaximum
      (fun t => criticalGaussianTest L p q (y t) (z t)) ω
      ∂(gaussianProduct (CriticalGaussianCoordinate L p q))) =
    ∫ ω, gaussianFiniteTestMaximum
      (fun t => criticalSupportedTensor L p q (y t) (z t)) ω
      ∂(gaussianProduct (CriticalSupportedCoordinate L p q)) := by
  calc
    _ = ∫ ω : CriticalGaussianCoordinate L p q → ℝ,
        gaussianFiniteTestMaximum
          (fun t => criticalSupportedTensor L p q (y t) (z t))
          (fun k => ω (criticalSupportedEmbed L p q k))
        ∂(gaussianProduct (CriticalGaussianCoordinate L p q)) := by
      apply integral_congr_ae
      filter_upwards with ω
      unfold gaussianFiniteTestMaximum
      congr 1
      funext t
      exact critical_supported_linear_identity L p q (y t) (z t) ω
    _ = _ := gaussian_finite_maximum_subfamily
      (criticalSupportedEmbed L p q) (critical_supported_embed_injective L p q) _

#print axioms critical_supported_embed_injective
#print axioms critical_supported_linear_identity
#print axioms critical_supported_maximum_identity
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Replicated Gaussian comparison for actual finite maxima, with all
measurability and attainment hypotheses discharged. The shared envelope
is the only analytic input beyond the increment and radius estimates. -/
theorem replicated_gaussian_actual_maximum_bound {B T J K : Type*}
    [Fintype B] [Nonempty B] [DecidableEq B] [Fintype T] [Nonempty T]
    [Fintype J] [Fintype K]
    (a : T → J → ℝ) (c : T → K → ℝ) (R H : ℝ)
    (hR : 0 ≤ R) (hH : 0 < H)
    (hcard : Real.log (Fintype.card B : ℝ) ≤ H)
    (ha : ∀ t, (∑ j, (a t j)^2) ≤ R^2)
    (hc : ∀ t t', (∑ j, (a t j-a t' j)^2) ≤
      ∑ k, (c t k-c t' k)^2)
    (E : (((B × J) ⊕ (K ⊕ B)) → ℝ) → ℝ)
    (hE : Integrable E (gaussianProduct ((B × J) ⊕ (K ⊕ B))))
    (henv : ∀ ω t, (∑ k, c t k * ω (Sum.inr (Sum.inl k))) ≤ E ω) :
    (∫ ω, gaussianFiniteTestMaximum
      (replicatedGaussianCoefficients (K := K) (B := B) a) ω
      ∂(gaussianProduct ((B × J) ⊕ (K ⊕ B)))) ≤
      (∫ ω, E ω ∂(gaussianProduct ((B × J) ⊕ (K ⊕ B)))) +
      R * Real.sqrt (2*H) := by
  let D := (B × J) ⊕ (K ⊕ B)
  let A : B × T → D → ℝ := replicatedGaussianCoefficients a
  let C : B × T → D → ℝ := sharedGaussianCoefficients c R
  let Q : (D → ℝ) → ℝ := fun ω =>
    finiteTestMaximum (fun b : B => ω (Sum.inr (Sum.inr b)))
  have hQm : Measurable Q :=
    measurable_finite_test_maximum
      (fun b : B => fun ω : D → ℝ => ω (Sum.inr (Sum.inr b)))
      (fun b => measurable_pi_apply (Sum.inr (Sum.inr b)))
  exact replicated_gaussian_maximum_bound a c R H hR hH hcard ha hc
    (gaussianFiniteTestMaximum A) (gaussianFiniteTestMaximum C) E Q
    (gaussian_finite_test_maximum_measurable A).aestronglyMeasurable
    (gaussian_finite_test_maximum_measurable C).aestronglyMeasurable
    hE hQm.aestronglyMeasurable
    (fun ω => finite_test_maximum_attained (fun t => ∑ j, A t j * ω j))
    (fun ω => finite_test_maximum_attained (fun t => ∑ j, C t j * ω j))
    (fun ω => by
      obtain ⟨b,hb,_⟩ := finite_test_maximum_attained
        (fun b : B => ω (Sum.inr (Sum.inr b)))
      exact ⟨b,hb⟩)
    (fun ω b => le_finite_test_maximum
      (fun b : B => ω (Sum.inr (Sum.inr b))) b)
    henv

/-- Finite unit Euclidean witnesses in replicated Gaussian blocks:
the cost of taking the maximum over blocks is additive, not a
dimension-dependent power loss. The finite test family is arbitrary. -/
theorem gaussian_replicated_unit_vector_bound {B T J : Type*}
    [Fintype B] [Nonempty B] [DecidableEq B] [Fintype T] [Nonempty T]
    [Fintype J]
    (a : T → J → ℝ) (H : ℝ) (hH : 0 < H)
    (hcard : Real.log (Fintype.card B : ℝ) ≤ H)
    (ha : ∀ t, norm2 (a t) ≤ 1) :
    (∫ ω, gaussianFiniteTestMaximum
      (replicatedGaussianCoefficients (K := J) (B := B) a) ω
      ∂(gaussianProduct ((B × J) ⊕ (J ⊕ B)))) ≤
      Real.sqrt (Fintype.card J : ℝ) + Real.sqrt (2*H) := by
  let D := (B × J) ⊕ (J ⊕ B)
  let e : J → D := fun j => Sum.inr (Sum.inl j)
  let E : (D → ℝ) → ℝ := fun ω => norm2 (fun j => ω (e j))
  have h := gaussian_subfamily_norm2_bound e
  have hrad (t : T) : (∑ j, (a t j)^2) ≤ (1 : ℝ)^2 := by
    have he := norm2_sq (a t)
    unfold sqNorm at he
    have hn : 0 ≤ norm2 (a t) := Real.sqrt_nonneg _
    nlinarith [ha t]
  have henv (ω : D → ℝ) (t : T) :
      (∑ j, a t j * ω (Sum.inr (Sum.inl j))) ≤ E ω := by
    have H' := dot_le_norm2 (a t) (fun j => ω (e j))
    exact H'.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha t)
        (show 0 ≤ E ω from Real.sqrt_nonneg _))
  have hb := replicated_gaussian_actual_maximum_bound
    (B := B) a a 1 H (by norm_num) hH hcard hrad
    (fun _ _ => le_rfl) E h.1 henv
  rw [one_mul] at hb
  exact hb.trans (add_le_add_right h.2 _)

#print axioms replicated_gaussian_actual_maximum_bound
#print axioms gaussian_replicated_unit_vector_bound
end Bennett

namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The common finite witness pool on replicated blocks can be evaluated
on any injectively embedded family of actual Gaussian coordinates.
This is the envelope used for the finest blocks in U and the padded
row blocks in V. The auxiliary comparison coordinates disappear. -/
theorem replicated_gaussian_subfamily_envelope {D B T J K : Type*}
    [Fintype D] [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype T] [Nonempty T] [Fintype J] [Fintype K]
    (e : B × J → D) (he : Function.Injective e) (a : T → J → ℝ) :
    Integrable (fun ω : D → ℝ =>
      finiteTestMaximum (fun t : B × T => ∑ j, a t.2 j * ω (e (t.1,j))))
      (gaussianProduct D) ∧
    (∫ ω : D → ℝ,
      finiteTestMaximum (fun t : B × T => ∑ j, a t.2 j * ω (e (t.1,j)))
      ∂(gaussianProduct D)) =
    ∫ ω, gaussianFiniteTestMaximum
      (replicatedGaussianCoefficients (B := B) (K := K) a) ω
      ∂(gaussianProduct ((B × J) ⊕ (K ⊕ B))) := by
  classical
  let A : B × T → B × J → ℝ := fun t k =>
    if k.1 = t.1 then a t.2 k.2 else 0
  have hlin (ω : B × J → ℝ) (t : B × T) :
      (∑ k, A t k * ω k) = ∑ j, a t.2 j * ω (t.1,j) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ b : B, if b = t.1 then
          (∑ j, a t.2 j * ω (b,j)) else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b = t.1 <;> simp [A,hb]
      _ = _ := by simp
  have hpoint (ω : B × J → ℝ) :
      gaussianFiniteTestMaximum A ω =
        finiteTestMaximum (fun t : B × T => ∑ j, a t.2 j * ω (t.1,j)) := by
    unfold gaussianFiniteTestMaximum
    congr 1
    funext t
    exact hlin ω t
  have hi : Integrable (gaussianFiniteTestMaximum A) (gaussianProduct (B × J)) :=
    gaussian_linear_selector_integrable A _
      (gaussian_finite_test_maximum_measurable A).aestronglyMeasurable
      (fun ω => by
        obtain ⟨t,ht,_⟩ := finite_test_maximum_attained (fun t => ∑ j, A t j * ω j)
        exact ⟨t,ht⟩)
  have hi' := ((gaussian_subfamily_preserves_product e he).integrable_comp
    hi.aestronglyMeasurable).2 hi
  constructor
  · have hfun : (fun ω : D → ℝ =>
        finiteTestMaximum (fun t : B × T => ∑ j, a t.2 j * ω (e (t.1,j)))) =
        (gaussianFiniteTestMaximum A ∘ (fun ω : D → ℝ => fun k => ω (e k))) := by
      funext ω
      exact (hpoint (fun k => ω (e k))).symm
    rw [hfun]
    exact hi'
  · calc
      _ = ∫ ω : D → ℝ, gaussianFiniteTestMaximum A (fun k => ω (e k))
          ∂(gaussianProduct D) := by
        apply integral_congr_ae
        filter_upwards with ω
        exact (hpoint (fun k => ω (e k))).symm
      _ = ∫ ω, gaussianFiniteTestMaximum A ω ∂(gaussianProduct (B × J)) :=
        gaussian_finite_maximum_subfamily e he A
      _ = ∫ ω : ((B × J) ⊕ (K ⊕ B)) → ℝ,
          gaussianFiniteTestMaximum A (fun k => ω (Sum.inl k))
          ∂(gaussianProduct ((B × J) ⊕ (K ⊕ B))) :=
        (gaussian_finite_maximum_subfamily Sum.inl Sum.inl_injective A).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with ω
        unfold gaussianFiniteTestMaximum
        congr 1
        funext t
        simp only [replicatedGaussianCoefficients, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, A]

/-- Actual matrix maxima on independent common-size blocks: no supplied
selectors, measurability assumptions or ambient padding variables. -/
theorem gaussian_replicated_matrix_actual_bound {B T I J : Type*}
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype T] [Nonempty T] [Fintype I] [Fintype J]
    (h v H : ℝ) (hh : 1 ≤ h) (hhv : h.HolderConjugate v)
    (hH : 0 < H) (hcard : Real.log (Fintype.card B : ℝ) ≤ H)
    (x : T → I → ℝ) (y : T → J → ℝ)
    (hx : ∀ t, norm2 (x t) ≤ 1)
    (hy : ∀ t, norm2 (y t) ≤ 1)
    (hyv : ∀ t, finiteLp v (y t) ≤ 1) :
    (∫ ω, gaussianFiniteTestMaximum
      (replicatedGaussianCoefficients (B := B) (K := I ⊕ J)
        (fun t (ij : I × J) => x t ij.1 * y t ij.2)) ω
      ∂(gaussianProduct ((B × (I × J)) ⊕ ((I ⊕ J) ⊕ B)))) ≤
      Real.sqrt (Fintype.card I : ℝ) +
        ((Fintype.card J : ℝ) * ∫ z : ℝ, |z|^h ∂(gaussianReal 0 1))^(1/h) +
        Real.sqrt (2*H) := by
  let D := (B × (I × J)) ⊕ ((I ⊕ J) ⊕ B)
  let A : B × T → D → ℝ :=
    replicatedGaussianCoefficients (fun t (ij : I × J) => x t ij.1 * y t ij.2)
  let C : B × T → D → ℝ := sharedGaussianCoefficients
    (fun t => Sum.elim (fun i => norm2 (y t) * x t i)
      (fun j => norm2 (x t) * y t j)) 1
  let Q : (D → ℝ) → ℝ := fun ω =>
    finiteTestMaximum (fun b : B => ω (Sum.inr (Sum.inr b)))
  have hQm : Measurable Q :=
    measurable_finite_test_maximum
      (fun b : B => fun ω : D → ℝ => ω (Sum.inr (Sum.inr b)))
      (fun b => measurable_pi_apply (Sum.inr (Sum.inr b)))
  exact gaussian_replicated_matrix_bound h v H hh hhv hH hcard x y hx hy hyv
    (gaussianFiniteTestMaximum A) (gaussianFiniteTestMaximum C) Q
    (gaussian_finite_test_maximum_measurable A).aestronglyMeasurable
    (gaussian_finite_test_maximum_measurable C).aestronglyMeasurable
    hQm.aestronglyMeasurable
    (fun ω => finite_test_maximum_attained (fun t => ∑ j, A t j * ω j))
    (fun ω => finite_test_maximum_attained (fun t => ∑ j, C t j * ω j))
    (fun ω => by
      obtain ⟨b,hb,_⟩ := finite_test_maximum_attained
        (fun b : B => ω (Sum.inr (Sum.inr b)))
      exact ⟨b,hb⟩)
    (fun ω b => le_finite_test_maximum
      (fun b : B => ω (Sum.inr (Sum.inr b))) b)

/-- Pool all normalized witnesses of V over the actual row blocks.
Their local maxima are dominated by one integrable envelope, whose
expectation has only the square-root dimensional and logarithmic costs. -/
theorem gaussian_V_common_block_envelope {D B T J : Type*}
    [Fintype D] [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype T] [Nonempty T] [Fintype J]
    (e : B × J → D) (he : Function.Injective e)
    (a : B → T → J → ℝ) (H : ℝ) (hH : 0 < H)
    (hcard : Real.log (Fintype.card B : ℝ) ≤ H)
    (ha : ∀ b t, norm2 (a b t) ≤ 1) :
    ∃ E : (D → ℝ) → ℝ,
      Integrable E (gaussianProduct D) ∧
      (∀ ω b t, (∑ j, a b t j * ω (e (b,j))) ≤ E ω) ∧
      (∫ ω, E ω ∂(gaussianProduct D)) ≤
        Real.sqrt (Fintype.card J : ℝ) + Real.sqrt (2*H) := by
  let w : B × T → J → ℝ := fun t => a t.1 t.2
  let E : (D → ℝ) → ℝ := fun ω =>
    finiteTestMaximum (fun t : B × (B × T) =>
      ∑ j, w t.2 j * ω (e (t.1,j)))
  have hs := replicated_gaussian_subfamily_envelope (K := J) e he w
  refine ⟨E, hs.1, ?_, ?_⟩
  · intro ω b t
    exact le_finite_test_maximum
      (fun k : B × (B × T) => ∑ j, w k.2 j * ω (e (k.1,j))) (b,(b,t))
  · unfold E
    rw [hs.2]
    exact gaussian_replicated_unit_vector_bound (B := B) w H hH hcard
      (fun t => ha t.1 t.2)

/-- Pool the actual normalized finest-block witnesses of U. The
comparison is dimension-sensitive in the long column direction. -/
theorem gaussian_U_common_block_envelope {D B T I J : Type*}
    [Fintype D] [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype T] [Nonempty T] [Fintype I] [Fintype J]
    (e : B × (I × J) → D) (he : Function.Injective e)
    (h v H : ℝ) (hh : 1 ≤ h) (hhv : h.HolderConjugate v)
    (hH : 0 < H) (hcard : Real.log (Fintype.card B : ℝ) ≤ H)
    (x : B → T → I → ℝ) (y : B → T → J → ℝ)
    (hx : ∀ b t, norm2 (x b t) ≤ 1)
    (hy : ∀ b t, norm2 (y b t) ≤ 1)
    (hyv : ∀ b t, finiteLp v (y b t) ≤ 1) :
    ∃ E : (D → ℝ) → ℝ,
      Integrable E (gaussianProduct D) ∧
      (∀ ω b t, (∑ ij : I × J, x b t ij.1 * y b t ij.2 * ω (e (b,ij))) ≤ E ω) ∧
      (∫ ω, E ω ∂(gaussianProduct D)) ≤
        Real.sqrt (Fintype.card I : ℝ) +
          ((Fintype.card J : ℝ) * ∫ z : ℝ, |z|^h ∂(gaussianReal 0 1))^(1/h) +
          Real.sqrt (2*H) := by
  let X : B × T → I → ℝ := fun t => x t.1 t.2
  let Y : B × T → J → ℝ := fun t => y t.1 t.2
  let a : B × T → I × J → ℝ := fun t ij => X t ij.1 * Y t ij.2
  let E : (D → ℝ) → ℝ := fun ω =>
    finiteTestMaximum (fun t : B × (B × T) =>
      ∑ ij, a t.2 ij * ω (e (t.1,ij)))
  have hs := replicated_gaussian_subfamily_envelope (K := I ⊕ J) e he a
  refine ⟨E, hs.1, ?_, ?_⟩
  · intro ω b t
    exact le_finite_test_maximum
      (fun k : B × (B × T) => ∑ ij, a k.2 ij * ω (e (k.1,ij))) (b,(b,t))
  · unfold E
    rw [hs.2]
    exact gaussian_replicated_matrix_actual_bound (B := B) h v H hh hhv hH hcard X Y
      (fun t => hx t.1 t.2) (fun t => hy t.1 t.2) (fun t => hyv t.1 t.2)

#print axioms replicated_gaussian_subfamily_envelope
#print axioms gaussian_replicated_matrix_actual_bound
#print axioms gaussian_V_common_block_envelope
#print axioms gaussian_U_common_block_envelope
end Bennett

namespace Bennett
open scoped BigOperators

/-- The coarser dyadic owner is constant throughout every finer block.
The quotient formula avoids a choice of representatives in U. -/
theorem dyadic_owner_nested (L : ℕ) (l k : Fin L) (hlk : l.val ≤ k.val)
    (g : Fin (2^k.val)) (j : Fin (2^(2*L-k.val))) :
    (dyadicOwner L l (dyadicColumnEquiv L k (g,j))).val =
      g.val / 2^(k.val-l.val) := by
  have hpow : (2 : ℕ)^(2*L-l.val) =
      2^(2*L-k.val) * 2^(k.val-l.val) := by
    rw [← pow_add]
    congr 1
    omega
  change (j.val + 2^(2*L-k.val)*g.val) / 2^(2*L-l.val) = _
  rw [hpow, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity : 0 < (2:ℕ)^(2*L-k.val)),
    Nat.div_eq_of_lt j.isLt, zero_add]

/-- All U coefficients involving a row vector are constant along
each finest block, at every level. -/
theorem dyadic_U_coefficient_constant (L : ℕ) (p q : ℝ)
    (l k : Fin L) (hlk : l.val ≤ k.val)
    (g : Fin (2^k.val)) (j j' : Fin (2^(2*L-k.val)))
    (y : CriticalDyadicRow L p q → ℝ) :
    (dyadicWeight L p (1/r0 p q) (1/s0 p q) l *
      norm2 (fun m : Fin (dyadicRows L (1/s0 p q) l) =>
        y ⟨l,dyadicOwner L l (dyadicColumnEquiv L k (g,j)),m⟩)) =
    dyadicWeight L p (1/r0 p q) (1/s0 p q) l *
      norm2 (fun m : Fin (dyadicRows L (1/s0 p q) l) =>
        y ⟨l,dyadicOwner L l (dyadicColumnEquiv L k (g,j')),m⟩) := by
  have he : dyadicOwner L l (dyadicColumnEquiv L k (g,j)) =
      dyadicOwner L l (dyadicColumnEquiv L k (g,j')) :=
    Fin.ext ((dyadic_owner_nested L l k hlk g j).trans
      (dyadic_owner_nested L l k hlk g j').symm)
  rw [he]

/-- The column coordinates of all levels are indexed by a single
rectangle (level, original column). This is an exact bijection. -/
def criticalUColumnEquiv (L : ℕ) :
    (Σ b : CriticalBlock L, CriticalBlockColumn L b) ≃
      Fin L × Fin (2^(2*L)) where
  toFun b := (b.1.1, dyadicColumnEquiv L b.1.1 (b.1.2,b.2))
  invFun t := ⟨⟨t.1, ((dyadicColumnEquiv L t.1).symm t.2).1⟩,
    ((dyadicColumnEquiv L t.1).symm t.2).2⟩
  left_inv := by
    rintro ⟨⟨l,g⟩,i⟩
    simp
  right_inv := by
    rintro ⟨l,i⟩
    simp

abbrev CriticalComparisonIndex (L : ℕ) (p q : ℝ) :=
  GaussianBlockIndex (CriticalBlockColumn L) (CriticalBlockRow L p q)

/-- Coordinates used in the U-process, in equal-size blocks at an
arbitrary finer level. No repeated Gaussian coordinates occur. -/
def criticalUFinestEmbed (L : ℕ) (p q : ℝ) (k : Fin L)
    (t : Fin (2^k.val) × (Fin L × Fin (2^(2*L-k.val)))) :
    CriticalComparisonIndex L p q :=
  Sum.inr (Sum.inl ((criticalUColumnEquiv L).symm
    (t.2.1, dyadicColumnEquiv L k (t.1,t.2.2))))

theorem critical_U_finest_embed_injective (L : ℕ) (p q : ℝ) (k : Fin L) :
    Function.Injective (criticalUFinestEmbed L p q k) := by
  rintro ⟨g,l,j⟩ ⟨g',l',j'⟩ h
  have he := Sum.inl_injective (Sum.inr_injective h)
  have hp := (criticalUColumnEquiv L).symm.injective he
  have hl := congrArg Prod.fst hp
  have hj := (dyadicColumnEquiv L k).injective (congrArg Prod.snd hp)
  have hg : g = g' := congrArg (fun a : Fin (2^k.val) × Fin (2^(2*L-k.val)) => a.1) hj
  have hcol : j = j' := congrArg (fun a : Fin (2^k.val) × Fin (2^(2*L-k.val)) => a.2) hj
  exact Prod.ext hg (Prod.ext hl hcol)

/-- Reindexing the mixed-square estimate to the finest blocks.
This retains the exact dimension factor rather than losing a power
of the total number of columns. -/
theorem U_finest_mixed_square_power (L : ℕ) (p q : ℝ)
    (hp : 1 < p) (hpq : p < q) (hq : q < 2) (k : Fin L)
    (hk : ∀ l : Fin L, l.val ≤ k.val)
    (y : CriticalDyadicRow L p q → ℝ)
    (hy : finiteLp (p/(p-1)) y ≤ 1) :
    ((2^(2*L-k.val) : ℕ) : ℝ) *
      (∑ g : Fin (2^k.val), (∑ l : Fin L,
        (dyadicWeight L p (1/r0 p q) (1/s0 p q) l *
          norm2 (fun m : Fin (dyadicRows L (1/s0 p q) l) =>
            y ⟨l,dyadicOwner L l
              (dyadicColumnEquiv L k (g,⟨0,by positivity⟩)),m⟩))^2)^(s0 p q/2))
      ≤ ((L:ℝ)^(1/p-1/2))^(s0 p q) := by
  let F : Fin (2^(2*L)) → ℝ := fun i =>
    (∑ l : Fin L, (dyadicWeight L p (1/r0 p q) (1/s0 p q) l *
      norm2 (fun m : Fin (dyadicRows L (1/s0 p q) l) =>
        y ⟨l,dyadicOwner L l i,m⟩))^2)^(s0 p q/2)
  have hF (g : Fin (2^k.val)) (j : Fin (2^(2*L-k.val))) :
      F (dyadicColumnEquiv L k (g,j)) =
        F (dyadicColumnEquiv L k (g,⟨0,by positivity⟩)) := by
    unfold F
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [dyadic_U_coefficient_constant L p q l k (hk l) g j
      ⟨0,by positivity⟩ y]
  have he : (∑ i, F i) = ((2^(2*L-k.val) : ℕ) : ℝ) *
      ∑ g : Fin (2^k.val), F (dyadicColumnEquiv L k (g,⟨0,by positivity⟩)) := by
    rw [← (dyadicColumnEquiv L k).sum_comp F, Fintype.sum_prod_type]
    simp_rw [hF]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hs : 0 < s0 p q := by linarith [s0_gt_two hp hpq hq]
  have hsum : 0 ≤ ∑ i, F i := by
    apply Finset.sum_nonneg
    intro i _
    exact Real.rpow_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg _) _
  have H : (∑ i, F i)^(1/s0 p q) ≤ (L:ℝ)^(1/p-1/2) :=
    U_dyadic_mixed_square_bound L p q hp hpq hq y hy
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg hsum _) H hs.le
  rw [← Real.rpow_mul hsum, show 1/s0 p q*s0 p q = 1 by field_simp,
    Real.rpow_one, he] at H'
  exact H'

#print axioms dyadic_owner_nested
#print axioms dyadic_U_coefficient_constant
#print axioms critical_U_finest_embed_injective
#print axioms U_finest_mixed_square_power
end Bennett

namespace Bennett
open scoped BigOperators

/-- Exact rearrangement of the actual U process into its finest
rectangular blocks. This is an equality, not an estimate of a
different Gaussian process. -/
theorem critical_U_finest_process_identity (L : ℕ) (p q : ℝ)
    (k : Fin L) (hk : ∀ l : Fin L, l.val ≤ k.val)
    (y : CriticalDyadicRow L p q → ℝ)
    (z : Fin (2^(2*L)) → ℝ)
    (ω : CriticalComparisonIndex L p q → ℝ) :
    (∑ b : CriticalBlock L, dyadicWeight L p (1/r0 p q) (1/s0 p q) b.1 *
      norm2 (fun m : CriticalBlockRow L p q b => y ⟨b.1,b.2,m⟩) *
      ∑ i : CriticalBlockColumn L b,
        z (dyadicColumnEquiv L b.1 (b.2,i)) * ω (Sum.inr (Sum.inl ⟨b,i⟩))) =
    ∑ g : Fin (2^k.val), ∑ lj : Fin L × Fin (2^(2*L-k.val)),
      (dyadicWeight L p (1/r0 p q) (1/s0 p q) lj.1 *
        norm2 (fun m : Fin (dyadicRows L (1/s0 p q) lj.1) =>
          y ⟨lj.1,dyadicOwner L lj.1
            (dyadicColumnEquiv L k (g,⟨0,by positivity⟩)),m⟩)) *
        z (dyadicColumnEquiv L k (g,lj.2)) *
        ω (criticalUFinestEmbed L p q k (g,lj)) := by
  classical
  let F : (Σ b : CriticalBlock L, CriticalBlockColumn L b) → ℝ := fun t =>
    (dyadicWeight L p (1/r0 p q) (1/s0 p q) t.1.1 *
      norm2 (fun m : CriticalBlockRow L p q t.1 => y ⟨t.1.1,t.1.2,m⟩)) *
      z (dyadicColumnEquiv L t.1.1 (t.1.2,t.2)) *
      ω (Sum.inr (Sum.inl t))
  have howner (l : Fin L) (i : Fin (2^(2*L))) :
      ((dyadicColumnEquiv L l).symm i).1 = dyadicOwner L l i := by
    have H := dyadicColumnEquiv_owner L l ((dyadicColumnEquiv L l).symm i)
    rw [Equiv.apply_symm_apply] at H
    exact H.symm
  calc
    _ = ∑ t, F t := by
      calc
        _ = ∑ b : CriticalBlock L, ∑ i : CriticalBlockColumn L b, F ⟨b,i⟩ := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          dsimp [F]
          ring
        _ = _ := (Fintype.sum_sigma F).symm
    _ = ∑ t : Fin L × Fin (2^(2*L)), F ((criticalUColumnEquiv L).symm t) :=
      ((criticalUColumnEquiv L).symm.sum_comp F).symm
    _ = ∑ l : Fin L, ∑ i : Fin (2^(2*L)), F ((criticalUColumnEquiv L).symm (l,i)) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ l : Fin L, ∑ gi : Fin (2^k.val) × Fin (2^(2*L-k.val)),
        F ((criticalUColumnEquiv L).symm (l,dyadicColumnEquiv L k gi)) := by
      apply Finset.sum_congr rfl
      intro l _
      exact ((dyadicColumnEquiv L k).sum_comp
        (fun i => F ((criticalUColumnEquiv L).symm (l,i)))).symm
    _ = ∑ g : Fin (2^k.val), ∑ lj : Fin L × Fin (2^(2*L-k.val)),
        F ((criticalUColumnEquiv L).symm (lj.1,dyadicColumnEquiv L k (g,lj.2))) := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro lj _
      rcases lj with ⟨l,j⟩
      have hcoe := dyadic_U_coefficient_constant L p q l k (hk l) g j
        ⟨0,by positivity⟩ y
      simp only [F,criticalUColumnEquiv,Equiv.coe_fn_symm_mk,criticalUFinestEmbed,
        Equiv.apply_symm_apply,howner]
      rw [hcoe]
      have hz : dyadicColumnEquiv L l
          (dyadicOwner L l (dyadicColumnEquiv L k (g,j)),
            ((dyadicColumnEquiv L l).symm (dyadicColumnEquiv L k (g,j))).2) =
          dyadicColumnEquiv L k (g,j) := by
        rw [← howner l (dyadicColumnEquiv L k (g,j))]
        exact (dyadicColumnEquiv L l).apply_symm_apply _
      rw [hz]

/-- Normalization is exact even for zero vectors; no epsilon or
compactness argument is needed for the finite Gaussian witnesses. -/
theorem finiteLp_zero_coordinate {I : Type*} [Fintype I]
    (r : ℝ) (hr : 0 < r) (x : I → ℝ) (hx : finiteLp r x = 0) (i : I) :
    x i = 0 := by
  have hs : 0 ≤ ∑ j, |x j|^r :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  have hpow : (finiteLp r x)^r = ∑ j, |x j|^r := by
    unfold finiteLp
    rw [← Real.rpow_mul hs, show 1/r*r = 1 by field_simp, Real.rpow_one]
  rw [hx, Real.zero_rpow hr.ne'] at hpow
  by_contra hn
  have hp : 0 < |x i|^r := Real.rpow_pos_of_pos (abs_pos.mpr hn) _
  have H := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
    Real.rpow_nonneg (abs_nonneg (x j)) r) (Finset.mem_univ i)
  linarith

noncomputable def finiteLpUnit {I : Type*} [Fintype I]
    (r : ℝ) (x : I → ℝ) (i : I) : ℝ :=
  (finiteLp r x)⁻¹ * x i

theorem finiteLp_unit_bound {I : Type*} [Fintype I]
    (r : ℝ) (hr : 0 < r) (x : I → ℝ) :
    finiteLp r (finiteLpUnit r x) ≤ 1 := by
  have hn : 0 ≤ finiteLp r x := by unfold finiteLp; positivity
  unfold finiteLpUnit
  rw [finiteLp_scale_nonnegative r _ hr (inv_nonneg.mpr hn)]
  by_cases h : finiteLp r x = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

theorem finiteLp_unit_reconstruct {I : Type*} [Fintype I]
    (r : ℝ) (hr : 0 < r) (x : I → ℝ) (i : I) :
    finiteLp r x * finiteLpUnit r x i = x i := by
  unfold finiteLpUnit
  by_cases h : finiteLp r x = 0
  · rw [finiteLp_zero_coordinate r hr x h i]
    simp
  · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem finiteLp_two_eq_norm2 {I : Type*} [Fintype I] (x : I → ℝ) :
    finiteLp 2 x = norm2 x := by
  simp only [finiteLp,norm2,sqNorm,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow]

#print axioms critical_U_finest_process_identity
#print axioms finiteLp_zero_coordinate
#print axioms finiteLp_unit_bound
#print axioms finiteLp_unit_reconstruct
#print axioms finiteLp_two_eq_norm2
end Bennett

namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- A bound for a finite power sum yields the corresponding norm
bound with the exact cardinality normalization. -/
theorem finiteLp_weighted_power_bound {I : Type*} [Fintype I]
    (h P K : ℝ) (hh : 0 < h) (hP : 0 < P) (hK : 0 ≤ K)
    (a : I → ℝ) (ha : P * (∑ i, |a i|^h) ≤ K^h) :
    finiteLp h a ≤ K / P^(1/h) := by
  have hs : 0 ≤ ∑ i, |a i|^h :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have H := Real.rpow_le_rpow (mul_nonneg hP.le hs) ha
    (show 0 ≤ 1/h by positivity)
  rw [Real.mul_rpow hP.le hs, ← Real.rpow_mul hK,
    show h*(1/h) = 1 by field_simp, Real.rpow_one] at H
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hP _)).2
  rw [mul_comm]
  exact H

/-- The local column masses preserve the global dual norm exactly. -/
theorem finiteLp_product_masses {B J : Type*} [Fintype B] [Fintype J]
    (u : ℝ) (hu : 0 < u) (z : B × J → ℝ) :
    finiteLp u (fun b : B => finiteLp u (fun j : J => z (b,j))) =
      finiteLp u z := by
  unfold finiteLp
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [abs_of_nonneg (Real.rpow_nonneg
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (z (b,j))) _) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (abs_nonneg (z (b,j))) _),
    show 1/u*u = 1 by field_simp, Real.rpow_one]

set_option maxHeartbeats 1500000 in
/-- The entire U process has an actual integrable envelope with
the correct inverse finest-column dimension. The zero witness
ensures pointwise nonnegativity without any loss in expectation. -/
theorem critical_U_actual_envelope (L : ℕ) (p q : ℝ)
    (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    (k : Fin L) (hk : ∀ l : Fin L, l.val ≤ k.val)
    {T : Type*} [Fintype T] [Nonempty T]
    (y : T → CriticalDyadicRow L p q → ℝ)
    (z : T → Fin (2^(2*L)) → ℝ)
    (hy : ∀ t, finiteLp (p/(p-1)) (y t) ≤ 1)
    (hz : ∀ t, finiteLp (s0 p q/(s0 p q-1)) (z t) ≤ 1)
    (H : ℝ) (hH : 0 < H)
    (hcard : Real.log ((2^k.val : ℕ) : ℝ) ≤ H) :
    ∃ U : (CriticalComparisonIndex L p q → ℝ) → ℝ,
      Integrable U (gaussianProduct (CriticalComparisonIndex L p q)) ∧
      (∀ ω t, (∑ b : CriticalBlock L,
        dyadicWeight L p (1/r0 p q) (1/s0 p q) b.1 *
          norm2 (fun m : CriticalBlockRow L p q b => y t ⟨b.1,b.2,m⟩) *
          ∑ i : CriticalBlockColumn L b,
            z t (dyadicColumnEquiv L b.1 (b.2,i)) *
              ω (Sum.inr (Sum.inl ⟨b,i⟩))) ≤ U ω) ∧
      (∫ ω, U ω ∂(gaussianProduct (CriticalComparisonIndex L p q))) ≤
        ((L:ℝ)^(1/p-1/2) / ((2^(2*L-k.val) : ℕ):ℝ)^(1/s0 p q)) *
          (Real.sqrt (L:ℝ) +
            (((2^(2*L-k.val) : ℕ):ℝ) *
              ∫ x : ℝ, |x|^(s0 p q) ∂(gaussianReal 0 1))^(1/s0 p q) +
            Real.sqrt (2*H)) := by
  classical
  let h := s0 p q
  let u := h/(h-1)
  let B := Fin (2^k.val)
  let J := Fin (2^(2*L-k.val))
  let P : ℝ := (2^(2*L-k.val) : ℕ)
  let K : ℝ := (L:ℝ)^(1/p-1/2)
  have hh : 2 < h := s0_gt_two hp hpq hq
  have hh0 : 0 < h := by linarith
  have hhu : h.HolderConjugate u := Real.HolderConjugate.conjExponent (by linarith)
  have hu0 : 0 < u := hhu.symm.pos
  have hu2 : u ≤ 2 := by
    dsimp [u]
    exact (div_le_iff₀ (by linarith : 0 < h-1)).2 (by linarith)
  have hP : 0 < P := by dsimp [P]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let A : B → T → Fin L → ℝ := fun g t l =>
    dyadicWeight L p (1/r0 p q) (1/s0 p q) l *
      norm2 (fun m : Fin (dyadicRows L (1/s0 p q) l) =>
        y t ⟨l,dyadicOwner L l (dyadicColumnEquiv L k (g,⟨0,by positivity⟩)),m⟩)
  let Z : B → T → J → ℝ := fun g t j => z t (dyadicColumnEquiv L k (g,j))
  let a : T → B → ℝ := fun t g => norm2 (A g t)
  let b : T → B → ℝ := fun t g => finiteLp u (Z g t)
  have ha (t : T) : finiteLp h (a t) ≤ K / P^(1/h) := by
    apply finiteLp_weighted_power_bound h P K hh0 hP hK
    have he (g : B) : |a t g|^h = (∑ l, (A g t l)^2)^(h/2) := by
      dsimp [a]
      rw [abs_of_nonneg (show 0 ≤ norm2 (A g t) from Real.sqrt_nonneg _),
        norm2, Real.sqrt_eq_rpow, ← Real.rpow_mul (sqNorm_nonneg _),
        show (1/2:ℝ)*h = h/2 by ring]
      rfl
    simp only [he]
    exact U_finest_mixed_square_power L p q hp hpq hq k hk (y t) (hy t)
  have hb (t : T) : finiteLp u (b t) ≤ 1 := by
    change finiteLp u (fun g : B => finiteLp u (fun j : J =>
      z t (dyadicColumnEquiv L k (g,j)))) ≤ 1
    rw [finiteLp_product_masses u hu0
      (fun gj : B × J => z t (dyadicColumnEquiv L k gj))]
    exact (finiteLp_reindex u (dyadicColumnEquiv L k) (z t)).trans_le (hz t)
  let X : B → Option T → Fin L → ℝ := fun g t =>
    match t with
    | none => fun _ => 0
    | some t => finiteLpUnit 2 (A g t)
  let Y : B → Option T → J → ℝ := fun g t =>
    match t with
    | none => fun _ => 0
    | some t => finiteLpUnit u (Z g t)
  have hX (g : B) (t : Option T) : norm2 (X g t) ≤ 1 := by
    cases t with
    | none => simp [X,norm2,sqNorm]
    | some t =>
      rw [← finiteLp_two_eq_norm2]
      exact finiteLp_unit_bound 2 (by norm_num) (A g t)
  have hYu (g : B) (t : Option T) : finiteLp u (Y g t) ≤ 1 := by
    cases t with
    | none =>
      simp only [Y,finiteLp,abs_zero,Real.zero_rpow hu0.ne',Finset.sum_const_zero,
        one_div,Real.zero_rpow (inv_ne_zero hu0.ne')]
      norm_num
    | some t => exact finiteLp_unit_bound u hu0 (Z g t)
  have hY (g : B) (t : Option T) : norm2 (Y g t) ≤ 1 :=
    (V_block_norm2_le_lp u hu0 hu2 (Y g t)).trans (hYu g t)
  obtain ⟨E,hEi,hE,hEb⟩ := gaussian_U_common_block_envelope
    (criticalUFinestEmbed L p q k) (critical_U_finest_embed_injective L p q k)
    h u H (by linarith) hhu hH (by simpa [B] using hcard) X Y hX hY hYu
  have hE0 (ω : CriticalComparisonIndex L p q → ℝ) : 0 ≤ E ω := by
    simpa [X,Y] using hE ω (⟨0,by positivity⟩ : B) none
  have hK' : 0 ≤ K / P^(1/h) := div_nonneg hK (Real.rpow_nonneg hP.le _)
  refine ⟨fun ω => (K / P^(1/h))*E ω,hEi.const_mul _,?_,?_⟩
  · intro ω t
    rw [critical_U_finest_process_identity L p q k hk (y t) (z t) ω]
    change (∑ g : B, ∑ lj : Fin L × J,
      A g t lj.1 * Z g t lj.2 * ω (criticalUFinestEmbed L p q k (g,lj))) ≤ _
    have hlocal (g : B) : (∑ lj : Fin L × J,
        A g t lj.1 * Z g t lj.2 * ω (criticalUFinestEmbed L p q k (g,lj))) ≤
        (a t g*b t g)*E ω := by
      have hrA (l : Fin L) : a t g * X g (some t) l = A g t l := by
        change norm2 (A g t) * finiteLpUnit 2 (A g t) l = _
        rw [← finiteLp_two_eq_norm2]
        exact finiteLp_unit_reconstruct 2 (by norm_num) (A g t) l
      have hrZ (j : J) : b t g * Y g (some t) j = Z g t j :=
        finiteLp_unit_reconstruct u hu0 (Z g t) j
      calc
        _ = (a t g*b t g)*∑ lj : Fin L × J,
            X g (some t) lj.1 * Y g (some t) lj.2 *
              ω (criticalUFinestEmbed L p q k (g,lj)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro lj _
          rw [← hrA lj.1,← hrZ lj.2]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hE ω g (some t))
          (mul_nonneg (Real.sqrt_nonneg _) (by dsimp [b]; unfold finiteLp; positivity))
    calc
      _ ≤ ∑ g : B, (a t g*b t g)*E ω := Finset.sum_le_sum fun g _ => hlocal g
      _ = (∑ g : B, a t g*b t g)*E ω := by rw [Finset.sum_mul]
      _ ≤ (K / P^(1/h))*E ω := by
        apply mul_le_mul_of_nonneg_right _ (hE0 ω)
        exact (finite_lp_holder h u hhu (a t) (b t)).trans
          ((mul_le_mul_of_nonneg_left (hb t)
            (by unfold finiteLp; positivity)).trans (by simpa only [mul_one] using ha t))
  · rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hK'
    simpa [B,J,P,h] using hEb

#print axioms finiteLp_weighted_power_bound
#print axioms finiteLp_product_masses
#print axioms critical_U_actual_envelope
end Bennett

namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Adding zero coefficients at the unused coordinates of a padded
Gaussian rectangle does not change the linear form. -/
theorem finite_sum_of_supported_embedding {Q P : Type*}
    [Fintype Q] [Fintype P] (f : Q → P) (hf : Function.Injective f)
    (a : P → ℝ) (ha : ∀ p, p ∉ Set.range f → a p = 0)
    (ω : P → ℝ) :
    (∑ p, a p * ω p) = ∑ q, a (f q) * ω (f q) := by
  classical
  calc
    _ = ∑ p ∈ Finset.univ.image f, a p * ω p := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      have hn : p ∉ Set.range f := by
        rintro ⟨q,rfl⟩
        exact hp (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,rfl⟩)
      rw [ha p hn,zero_mul]
    _ = _ := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact hf h

/-- The finite maximum on the actual row coordinates has the same
expectation as the maximum with its zero-padded coefficients. Thus
padding does not require additional random variables in the original
U/V comparison space. -/
theorem gaussian_supported_embedding_maximum {D Q P T : Type*}
    [Fintype D] [Fintype Q] [Fintype P] [Fintype T] [Nonempty T]
    (e : Q → D) (he : Function.Injective e)
    (f : Q → P) (hf : Function.Injective f)
    (a : T → P → ℝ) (ha : ∀ t p, p ∉ Set.range f → a t p = 0) :
    Integrable (fun ω : D → ℝ =>
      gaussianFiniteTestMaximum (fun t q => a t (f q)) (fun q => ω (e q)))
      (gaussianProduct D) ∧
    (∫ ω : D → ℝ,
      gaussianFiniteTestMaximum (fun t q => a t (f q)) (fun q => ω (e q))
      ∂(gaussianProduct D)) =
    ∫ ω : P → ℝ, gaussianFiniteTestMaximum a ω ∂(gaussianProduct P) := by
  let A : T → Q → ℝ := fun t q => a t (f q)
  have hi : Integrable (gaussianFiniteTestMaximum A) (gaussianProduct Q) :=
    gaussian_linear_selector_integrable A _
      (gaussian_finite_test_maximum_measurable A).aestronglyMeasurable
      (fun ω => by
        obtain ⟨t,ht,_⟩ := finite_test_maximum_attained (fun t => ∑ q, A t q * ω q)
        exact ⟨t,ht⟩)
  constructor
  · exact ((gaussian_subfamily_preserves_product e he).integrable_comp
      hi.aestronglyMeasurable).2 hi
  · calc
      _ = ∫ ω : Q → ℝ, gaussianFiniteTestMaximum A ω ∂(gaussianProduct Q) :=
        gaussian_finite_maximum_subfamily e he A
      _ = ∫ ω : P → ℝ, gaussianFiniteTestMaximum A (fun q => ω (f q))
          ∂(gaussianProduct P) :=
        (gaussian_finite_maximum_subfamily f hf A).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with ω
        unfold gaussianFiniteTestMaximum
        congr 1
        funext t
        exact (finite_sum_of_supported_embedding f hf (a t) (ha t) ω).symm

/-- Row chunks may have missing entries. Independent padded
unit-vector comparison still bounds the actual finite witnesses,
with only the common chunk size and logarithm of the chunk count. -/
theorem gaussian_V_padded_chunk_envelope {D Q B T J : Type*}
    [Fintype D] [Fintype Q] [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype T] [Nonempty T] [Fintype J]
    (e : Q → D) (he : Function.Injective e)
    (f : Q → B × J) (hf : Function.Injective f)
    (a : B → T → J → ℝ) (H : ℝ) (hH : 0 < H)
    (hcard : Real.log (Fintype.card B : ℝ) ≤ H)
    (ha : ∀ b t, norm2 (a b t) ≤ 1)
    (hsupport : ∀ b t j, (b,j) ∉ Set.range f → a b t j = 0) :
    ∃ E : (D → ℝ) → ℝ,
      Integrable E (gaussianProduct D) ∧
      (∀ ω b t, (∑ q, (if (f q).1 = b then a b t (f q).2 else 0) *
        ω (e q)) ≤ E ω) ∧
      (∫ ω, E ω ∂(gaussianProduct D)) ≤
        Real.sqrt (Fintype.card J : ℝ) + Real.sqrt (2*H) := by
  classical
  let A : B × T → B × J → ℝ := fun t k =>
    if k.1 = t.1 then a t.1 t.2 k.2 else 0
  have hsup (t : B × T) (k : B × J) (hk : k ∉ Set.range f) : A t k = 0 := by
    rcases k with ⟨b,j⟩
    by_cases hb : b = t.1
    · subst b
      simpa [A] using hsupport t.1 t.2 j hk
    · simp [A,hb]
  let E : (D → ℝ) → ℝ := fun ω =>
    gaussianFiniteTestMaximum (fun t q => A t (f q)) (fun q => ω (e q))
  have hs := gaussian_supported_embedding_maximum e he f hf A hsup
  obtain ⟨F,hFi,hF,hFb⟩ := gaussian_V_common_block_envelope
    (D := B × J) (fun k : B × J => k) Function.injective_id
    a H hH hcard ha
  have hi : Integrable (gaussianFiniteTestMaximum A) (gaussianProduct (B × J)) :=
    gaussian_linear_selector_integrable A _
      (gaussian_finite_test_maximum_measurable A).aestronglyMeasurable
      (fun ω => by
        obtain ⟨t,ht,_⟩ := finite_test_maximum_attained (fun t => ∑ k, A t k * ω k)
        exact ⟨t,ht⟩)
  have hlin (ω : B × J → ℝ) (t : B × T) :
      (∑ k, A t k * ω k) = ∑ j, a t.1 t.2 j * ω (t.1,j) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ b : B, if b = t.1 then (∑ j, a t.1 t.2 j * ω (b,j)) else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b = t.1 <;> simp [A,hb]
      _ = _ := by simp
  refine ⟨E,hs.1,?_,?_⟩
  · intro ω b t
    exact le_finite_test_maximum
      (fun s : B × T => ∑ q, A s (f q) * ω (e q)) (b,t)
  · unfold E
    rw [hs.2]
    apply le_trans (integral_mono hi hFi ?_) hFb
    intro ω
    apply finite_test_maximum_le
    intro t
    rw [hlin]
    exact hF ω t.1 t.2

/-- A block of S rows can be embedded in floor(S/M)+1 chunks of
length M. The final unused coordinates are genuinely just padding. -/
def rowChunkEmbed {C : Type*} (S : C → ℕ) (M : ℕ) (hM : 0 < M)
    (q : Σ b : C, Fin (S b)) :
    (Σ b : C, Fin (S b / M + 1)) × Fin M :=
  (⟨q.1,⟨q.2.val / M, Nat.lt_succ_of_le (Nat.div_le_div_right q.2.isLt.le)⟩⟩,
    ⟨q.2.val % M,Nat.mod_lt _ hM⟩)

theorem row_chunk_embed_injective {C : Type*} (S : C → ℕ)
    (M : ℕ) (hM : 0 < M) :
    Function.Injective (rowChunkEmbed S M hM) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have hb : b = c := congrArg (fun z : (Σ b : C, Fin (S b / M + 1)) × Fin M =>
    z.1.1) h
  subst c
  have hq : i.val / M = j.val / M := by
    have H := congrArg Prod.fst h
    exact congrArg (fun z : Σ b : C, Fin (S b / M + 1) => z.2.val) H
  have hr : i.val % M = j.val % M :=
    congrArg (fun z : (Σ b : C, Fin (S b / M + 1)) × Fin M => z.2.val) h
  have hij : i = j := by
    apply Fin.ext
    calc
      i.val = i.val % M + M * (i.val / M) := (Nat.mod_add_div _ _).symm
      _ = j.val % M + M * (j.val / M) := by rw [hq,hr]
      _ = j.val := Nat.mod_add_div _ _
  cases hij
  rfl

/-- Padding to a common size wastes at most a factor two in row
count when the common size is no greater than the actual size. -/
theorem row_chunk_card_bound (S M : ℕ) (hMS : M ≤ S) :
    (S / M + 1) * M ≤ 2*S := by
  rw [Nat.add_mul,one_mul]
  have h := Nat.div_mul_le_self S M
  omega

#print axioms finite_sum_of_supported_embedding
#print axioms gaussian_supported_embedding_maximum
#print axioms gaussian_V_padded_chunk_envelope
#print axioms row_chunk_embed_injective
#print axioms row_chunk_card_bound
end Bennett

namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Extension by zero along a finite injection, without choosing
arbitrary coordinates at the padded sites. -/
noncomputable def finiteZeroExtend {Q P : Type*} (f : Q → P)
    (x : Q → ℝ) (j : P) : ℝ := by
  classical
  exact if h : ∃ i, f i = j then x (Classical.choose h) else 0

theorem finite_zero_extend_apply {Q P : Type*} (f : Q → P)
    (hf : Function.Injective f) (x : Q → ℝ) (i : Q) :
    finiteZeroExtend f x (f i) = x i := by
  classical
  unfold finiteZeroExtend
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  rw [dif_pos h, hf (Classical.choose_spec h)]

theorem finite_zero_extend_outside {Q P : Type*} (f : Q → P)
    (x : Q → ℝ) (j : P) (hj : j ∉ Set.range f) :
    finiteZeroExtend f x j = 0 := by
  classical
  unfold finiteZeroExtend
  have hn : ¬ ∃ i, f i = j := fun h => hj h
  rw [dif_neg hn]

/-- Squared mass is preserved exactly under zero padding. -/
theorem finite_zero_extend_sqNorm {Q P : Type*} [Fintype Q] [Fintype P]
    (f : Q → P) (hf : Function.Injective f) (x : Q → ℝ) :
    sqNorm (finiteZeroExtend f x) = sqNorm x := by
  unfold sqNorm
  simp only [pow_two]
  rw [finite_sum_of_supported_embedding f hf (finiteZeroExtend f x)
    (fun j hj => finite_zero_extend_outside f x j hj) (finiteZeroExtend f x)]
  simp only [finite_zero_extend_apply f hf x]

/-- Partitioned Euclidean mass: the sum of the squared norms of
the masked pieces is precisely the squared norm of the original
vector, including empty pieces. -/
theorem partition_mask_sqNorm {Q B : Type*} [Fintype Q] [Fintype B]
    [DecidableEq B] (owner : Q → B) (x : Q → ℝ) :
    (∑ b, sqNorm (fun q => if owner q = b then x q else 0)) = sqNorm x := by
  classical
  simp only [sqNorm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  have he (b : B) : (if owner q = b then x q else 0)^2 =
      if owner q = b then (x q)^2 else 0 := by
    by_cases hb : owner q = b <;> simp [hb]
  simp_rw [he]
  simp [eq_comm]

/-- Cauchy-Schwarz over the chunks uses the number of chunks,
not the total number of original Gaussian coordinates. -/
theorem partition_mask_norm2_sum {Q B : Type*} [Fintype Q] [Fintype B]
    [DecidableEq B] (owner : Q → B) (x : Q → ℝ) :
    (∑ b, norm2 (fun q => if owner q = b then x q else 0)) ≤
      Real.sqrt (Fintype.card B : ℝ) * norm2 x := by
  let v : B → ℝ := fun b => norm2 (fun q => if owner q = b then x q else 0)
  have H := dot_le_norm2 (fun _ : B => (1:ℝ)) v
  have hv : norm2 v = norm2 x := by
    unfold norm2
    congr 1
    change (∑ b, (norm2 (fun q => if owner q = b then x q else 0))^2) = _
    simp only [norm2_sq]
    exact partition_mask_sqNorm owner x
  have h1 : norm2 (fun _ : B => (1:ℝ)) = Real.sqrt (Fintype.card B : ℝ) := by
    simp [norm2,sqNorm]
  rw [h1,hv] at H
  simpa [dot,v] using H

set_option maxHeartbeats 1500000 in
/-- A generic supported chunk partition gives a simultaneous
bound on all actual row linear forms. Padding and normalizing a
piece do not change its reconstruction, even when it is zero. -/
theorem gaussian_V_partitioned_witnesses {D Q B T J : Type*}
    [Fintype D] [Fintype Q] [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype T] [Nonempty T] [Fintype J]
    (e : Q → D) (he : Function.Injective e)
    (f : Q → B × J) (hf : Function.Injective f)
    (x : T → Q → ℝ) (H : ℝ) (hH : 0 < H)
    (hcard : Real.log (Fintype.card B : ℝ) ≤ H) :
    ∃ E : (D → ℝ) → ℝ, Integrable E (gaussianProduct D) ∧
      (∀ ω, 0 ≤ E ω) ∧
      (∀ ω b t, (∑ q, (if (f q).1 = b then x t q else 0) * ω (e q)) ≤
        norm2 (fun q => if (f q).1 = b then x t q else 0) * E ω) ∧
      (∫ ω, E ω ∂(gaussianProduct D)) ≤
        Real.sqrt (Fintype.card J : ℝ) + Real.sqrt (2*H) := by
  classical
  let X : B → T → Q → ℝ := fun b t q => if (f q).1 = b then x t q else 0
  let W : B → T → B × J → ℝ := fun b t => finiteZeroExtend f (X b t)
  let a : B → Option T → J → ℝ := fun b t j =>
    match t with
    | none => 0
    | some t => (norm2 (X b t))⁻¹ * W b t (b,j)
  have hW (b : B) (t : T) : norm2 (W b t) = norm2 (X b t) := by
    unfold norm2
    rw [finite_zero_extend_sqNorm f hf]
  have hlocal (b : B) (t : T) : norm2 (fun j => W b t (b,j)) ≤ norm2 (X b t) := by
    rw [← hW b t]
    unfold norm2
    apply Real.sqrt_le_sqrt
    unfold sqNorm
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun c : B => ∑ j : J, (W b t (c,j))^2)
      (fun c _ => Finset.sum_nonneg fun j _ => sq_nonneg (W b t (c,j))) (Finset.mem_univ b)
  have ha (b : B) (t : Option T) : norm2 (a b t) ≤ 1 := by
    cases t with
    | none => simp [a,norm2,sqNorm]
    | some t =>
      rw [← finiteLp_two_eq_norm2]
      change finiteLp 2 (fun j => (norm2 (X b t))⁻¹ * W b t (b,j)) ≤ 1
      have hnonneg : 0 ≤ (norm2 (X b t))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [finiteLp_scale_nonnegative 2 (norm2 (X b t))⁻¹ (by norm_num)
        hnonneg (fun j : J => W b t (b,j)), finiteLp_two_eq_norm2]
      by_cases h : norm2 (X b t) = 0
      · simp [h]
      · calc
          _ ≤ (norm2 (X b t))⁻¹ * norm2 (X b t) :=
            mul_le_mul_of_nonneg_left (hlocal b t) (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = 1 := inv_mul_cancel₀ h
  have hs (b : B) (t : Option T) (j : J) (hj : (b,j) ∉ Set.range f) :
      a b t j = 0 := by
    cases t with
    | none => rfl
    | some t =>
      dsimp [a,W]
      rw [finite_zero_extend_outside f (X b t) (b,j) hj,mul_zero]
  obtain ⟨E,hEi,hE,hEb⟩ := gaussian_V_padded_chunk_envelope e he f hf a H hH hcard ha hs
  have hE0 (ω : D → ℝ) : 0 ≤ E ω := by
    let b : B := Classical.choice inferInstance
    simpa [a] using hE ω b none
  refine ⟨E,hEi,hE0,?_,hEb⟩
  intro ω b t
  have hrec (q : Q) : norm2 (X b t) *
      (if (f q).1 = b then a b (some t) (f q).2 else 0) = X b t q := by
    by_cases hb : (f q).1 = b
    · rw [if_pos hb]
      have hpair : (b,(f q).2) = f q := Prod.ext hb.symm rfl
      change norm2 (X b t) * ((norm2 (X b t))⁻¹ * W b t (b,(f q).2)) = _
      rw [hpair]
      change norm2 (X b t) * ((norm2 (X b t))⁻¹ * finiteZeroExtend f (X b t) (f q)) = _
      rw [finite_zero_extend_apply f hf]
      rw [← finiteLp_two_eq_norm2]
      exact finiteLp_unit_reconstruct 2 (by norm_num) (X b t) q
    · simp [hb,X]
  change (∑ q, X b t q * ω (e q)) ≤ norm2 (X b t) * E ω
  calc
    _ = norm2 (X b t) * ∑ q, (if (f q).1 = b then a b (some t) (f q).2 else 0) *
        ω (e q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [← mul_assoc,hrec q]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hE ω b (some t)) (Real.sqrt_nonneg _)

#print axioms finite_zero_extend_apply
#print axioms finite_zero_extend_outside
#print axioms finite_zero_extend_sqNorm
#print axioms partition_mask_sqNorm
#print axioms partition_mask_norm2_sum
#print axioms gaussian_V_partitioned_witnesses
end Bennett

namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Restrict a masked sum on dependent row coordinates to its
actual row block. This accounts for dependent indices explicitly. -/
theorem sigma_owner_mask_sum {C : Type*} [Fintype C] [DecidableEq C]
    {I J : C → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (J b)]
    (owner : (b : C) → I b → J b) (F : (Σ b, I b) → ℝ)
    (b : C) (j : J b) :
    (∑ q : Σ c, I c, if (⟨q.1,owner q.1 q.2⟩ : Σ c, J c) = ⟨b,j⟩
      then F q else 0) =
    ∑ i : I b, if owner b i = j then F ⟨b,i⟩ else 0 := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single b]
  · apply Finset.sum_congr rfl
    intro i _
    simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro i _
    have hn : (⟨c,owner c i⟩ : Σ c, J c) ≠ ⟨b,j⟩ := by
      intro he
      exact hc (congrArg Sigma.fst he)
    rw [if_neg hn]
  · simp

/-- The padded Gaussian bound for every actual row block, with its
own number of chunks, rather than the total number of chunks. -/
theorem gaussian_V_row_block_envelope {D C T : Type*}
    [Fintype D] [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype T] [Nonempty T]
    (S : C → ℕ) (M : ℕ) (hM : 0 < M)
    (e : (Σ b : C, Fin (S b)) → D) (he : Function.Injective e)
    (y : T → (b : C) → Fin (S b) → ℝ)
    (H : ℝ) (hH : 0 < H)
    (hcard : Real.log (Fintype.card (Σ b : C, Fin (S b/M+1)) : ℝ) ≤ H) :
    ∃ E : (D → ℝ) → ℝ, Integrable E (gaussianProduct D) ∧
      (∀ ω, 0 ≤ E ω) ∧
      (∀ ω b t, (∑ j : Fin (S b), y t b j * ω (e ⟨b,j⟩)) ≤
        (Real.sqrt ((S b/M+1 : ℕ):ℝ) * norm2 (y t b))*E ω) ∧
      (∫ ω, E ω ∂(gaussianProduct D)) ≤ Real.sqrt (M:ℝ)+Real.sqrt (2*H) := by
  classical
  let Q := Σ b : C, Fin (S b)
  let B := Σ b : C, Fin (S b/M+1)
  let f := rowChunkEmbed S M hM
  let x : T → Q → ℝ := fun t q => y t q.1 q.2
  let owner (b : C) (j : Fin (S b)) : Fin (S b/M+1) :=
    ⟨j.val/M,Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)⟩
  letI : Nonempty B := ⟨⟨Classical.choice (inferInstance : Nonempty C), ⟨0, Nat.zero_lt_succ _⟩⟩⟩
  obtain ⟨E,hEi,hE0,hE,hEb⟩ := gaussian_V_partitioned_witnesses
    e he f (row_chunk_embed_injective S M hM) x H hH hcard
  refine ⟨E,hEi,hE0,?_,by simpa using hEb⟩
  intro ω b t
  have hmask (k : Fin (S b/M+1)) :
      (∑ j : Fin (S b), (if owner b j = k then y t b j else 0)*ω (e ⟨b,j⟩)) ≤
        norm2 (fun j : Fin (S b) => if owner b j = k then y t b j else 0)*E ω := by
    have H' := hE ω (⟨b,k⟩ : B) t
    have hl : (∑ q : Q, (if (f q).1 = (⟨b,k⟩ : B) then x t q else 0)*ω (e q)) =
        ∑ j : Fin (S b), (if owner b j = k then y t b j else 0)*ω (e ⟨b,j⟩) := by
      calc
        _ = ∑ q : Q, if (⟨q.1,owner q.1 q.2⟩ : B) = ⟨b,k⟩ then
            x t q*ω (e q) else 0 := by
          apply Finset.sum_congr rfl
          intro q _
          change (if (⟨q.1,owner q.1 q.2⟩ : B) = ⟨b,k⟩ then
            x t q else 0)*ω (e q) = _
          split_ifs <;> simp
        _ = ∑ j : Fin (S b), if owner b j = k then y t b j*ω (e ⟨b,j⟩) else 0 :=
          sigma_owner_mask_sum owner (fun q => x t q * ω (e q)) b k
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> simp
    have hn : norm2 (fun q : Q => if (f q).1 = (⟨b,k⟩ : B) then x t q else 0) =
        norm2 (fun j : Fin (S b) => if owner b j = k then y t b j else 0) := by
      unfold norm2 sqNorm
      congr 1
      calc
        _ = ∑ q : Q, if (⟨q.1,owner q.1 q.2⟩ : B) = ⟨b,k⟩ then
            (x t q)^2 else 0 := by
          apply Finset.sum_congr rfl
          intro q _
          change (if (⟨q.1,owner q.1 q.2⟩ : B) = ⟨b,k⟩ then
            x t q else 0)^2 = _
          split_ifs <;> simp
        _ = ∑ j : Fin (S b), if owner b j = k then (y t b j)^2 else 0 :=
          sigma_owner_mask_sum owner (fun q => (x t q)^2) b k
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : owner b j = k
          · simp only [if_pos hj]
          · simp only [if_neg hj, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [hl,hn] at H'
    exact H'
  have hsum : (∑ k : Fin (S b/M+1), ∑ j : Fin (S b),
      (if owner b j = k then y t b j else 0)*ω (e ⟨b,j⟩)) =
      ∑ j : Fin (S b), y t b j*ω (e ⟨b,j⟩) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    simp [eq_comm]
  rw [← hsum]
  calc
    _ ≤ ∑ k : Fin (S b/M+1),
        norm2 (fun j : Fin (S b) => if owner b j = k then y t b j else 0)*E ω :=
      Finset.sum_le_sum fun k _ => hmask k
    _ = (∑ k : Fin (S b/M+1),
        norm2 (fun j : Fin (S b) => if owner b j = k then y t b j else 0))*E ω := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa using partition_mask_norm2_sum (owner b) (y t b)) (hE0 ω)

/-- The exact dimension cancellation in V: after multiplying by
S^(-1/p), the local Euclidean witness bound costs only sqrt(2/M). -/
theorem V_chunk_dimension_cancellation (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (S M : ℕ) (hM : 0 < M) (hMS : M ≤ S) (y : Fin S → ℝ) :
    (S:ℝ)^(-1/p) * (Real.sqrt ((S/M+1 : ℕ):ℝ)*norm2 y) ≤
      Real.sqrt (2/(M:ℝ)) * finiteLp (p/(p-1)) y := by
  let v := p/(p-1)
  have hp0 : 0 < p := by linarith
  have hS : 0 < (S:ℝ) := by exact_mod_cast lt_of_lt_of_le hM hMS
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hv : 2 ≤ v := (le_div_iff₀ (by linarith : 0 < p-1)).2 (by linarith)
  have hinv : 1/v = 1-1/p := by
    dsimp [v]
    field_simp [hp0.ne', show p-1 ≠ 0 by linarith]
  have hnorm : norm2 y ≤ (S:ℝ)^(1/2-1/v)*finiteLp v y := by
    rw [← finiteLp_two_eq_norm2]
    simpa using finiteLp_cardinal_comparison 2 v (by norm_num) hv y
  have hcount : (((S/M+1 : ℕ):ℝ)) ≤ 2*(S:ℝ)/(M:ℝ) := by
    apply (le_div_iff₀ hM').2
    exact_mod_cast row_chunk_card_bound S M hMS
  have hroot := Real.sqrt_le_sqrt hcount
  have hr : Real.sqrt (2*(S:ℝ)/(M:ℝ)) =
      Real.sqrt (2/(M:ℝ))*(S:ℝ)^(1/2:ℝ) := by
    rw [show 2*(S:ℝ)/(M:ℝ) = (2/(M:ℝ))*(S:ℝ) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2/(M:ℝ)),Real.sqrt_eq_rpow (x := (S:ℝ))]
  rw [hr] at hroot
  calc
    _ ≤ (S:ℝ)^(-1/p) *
        ((Real.sqrt (2/(M:ℝ))*(S:ℝ)^(1/2:ℝ)) *
          ((S:ℝ)^(1/2-1/v)*finiteLp v y)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hS.le _)
      exact mul_le_mul hroot hnorm (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hS.le _))
    _ = _ := by
      have he : (-1/p:ℝ)+1/2+(1/2-1/v) = 0 := by rw [hinv]; ring
      calc
        _ = Real.sqrt (2/(M:ℝ)) *
            (((S:ℝ)^(-1/p)*(S:ℝ)^(1/2:ℝ))*(S:ℝ)^(1/2-1/v)) *
            finiteLp v y := by ring
        _ = _ := by rw [← Real.rpow_add hS,← Real.rpow_add hS,he,Real.rpow_zero,mul_one]

#print axioms sigma_owner_mask_sum
#print axioms gaussian_V_row_block_envelope
#print axioms V_chunk_dimension_cancellation
end Bennett

namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

def criticalVRowEquiv (L : ℕ) (p q : ℝ) :
    (Σ b : CriticalBlock L, CriticalBlockRow L p q b) ≃ CriticalDyadicRow L p q where
  toFun t := ⟨t.1.1,t.1.2,t.2⟩
  invFun t := ⟨⟨t.1,t.2.1⟩,t.2.2⟩
  left_inv := by rintro ⟨⟨l,g⟩,j⟩; rfl
  right_inv := by rintro ⟨l,g,j⟩; rfl

/-- The outer norm of the local masses is the original norm, also
for dependent finite row families. -/
theorem finiteLp_sigma_masses {C : Type*} [Fintype C]
    {J : C → Type*} [∀ b, Fintype (J b)]
    (r : ℝ) (hr : 0 < r) (y : (b : C) → J b → ℝ) :
    finiteLp r (fun b => finiteLp r (y b)) =
      finiteLp r (fun j : Σ b, J b => y j.1 j.2) := by
  unfold finiteLp
  rw [Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  have h0 : 0 ≤ ∑ j, |y b j|^r :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [abs_of_nonneg (Real.rpow_nonneg h0 _),← Real.rpow_mul h0,
    show 1/r*r = 1 by field_simp,Real.rpow_one]

set_option maxHeartbeats 1500000 in
/-- The actual V-process, with explicit chunk dimension and logarithmic
cost. No random row norm assumption remains. -/
theorem critical_V_actual_envelope (L : ℕ) (p q : ℝ)
    (hL : 0 < L) (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    {T : Type*} [Fintype T] [Nonempty T]
    (y : T → CriticalDyadicRow L p q → ℝ)
    (z : T → Fin (2^(2*L)) → ℝ)
    (hy : ∀ t, finiteLp (p/(p-1)) (y t) ≤ 1)
    (hz : ∀ t, finiteLp (s0 p q/(s0 p q-1)) (z t) ≤ 1)
    (M : ℕ) (hM : 0 < M)
    (hMS : ∀ l : Fin L, M ≤ dyadicRows L (1/s0 p q) l)
    (H : ℝ) (hH : 0 < H)
    (hcard : Real.log (Fintype.card
      (Σ b : CriticalBlock L, Fin (dyadicRows L (1/s0 p q) b.1/M+1)) : ℝ) ≤ H) :
    ∃ V : (CriticalComparisonIndex L p q → ℝ) → ℝ,
      Integrable V (gaussianProduct (CriticalComparisonIndex L p q)) ∧
      (∀ ω t, (∑ b : CriticalBlock L,
        dyadicWeight L p (1/r0 p q) (1/s0 p q) b.1 *
          norm2 (fun i : CriticalBlockColumn L b => z t (dyadicColumnEquiv L b.1 (b.2,i))) *
          ∑ j : CriticalBlockRow L p q b,
            y t ⟨b.1,b.2,j⟩ * ω (Sum.inr (Sum.inr ⟨b,j⟩))) ≤ V ω) ∧
      (∫ ω, V ω ∂(gaussianProduct (CriticalComparisonIndex L p q))) ≤
        (Real.sqrt (2/(M:ℝ)) *
          (((1/(1-(2 : ℝ)^(-(p*(1/r0 p q)))))^(1/p) +
            Real.sqrt 2 * (1/(1-(2 : ℝ)^(-(1/(s0 p q/(s0 p q-1))-1/2))))) *
            ((2*L+1 : ℕ):ℝ)^(1/r0 p q))) *
        (Real.sqrt (M:ℝ)+Real.sqrt (2*H)) := by
  classical
  let C := CriticalBlock L
  let S : C → ℕ := fun b => dyadicRows L (1/s0 p q) b.1
  let v := p/(p-1)
  let u := s0 p q/(s0 p q-1)
  let d := 1/r0 p q
  let K := ((1/(1-(2 : ℝ)^(-(p*d))))^(1/p) +
      Real.sqrt 2 * (1/(1-(2 : ℝ)^(-(1/u-1/2))))) *
        ((2*L+1 : ℕ):ℝ)^d
  letI : Nonempty C := ⟨⟨⟨0,hL⟩,⟨0,by positivity⟩⟩⟩
  let e : (Σ b : C, Fin (S b)) → CriticalComparisonIndex L p q :=
    fun j => Sum.inr (Sum.inr j)
  have he : Function.Injective e := fun _ _ hh =>
    Sum.inr_injective (Sum.inr_injective hh)
  let Y : T → (b : C) → Fin (S b) → ℝ := fun t b j => y t ⟨b.1,b.2,j⟩
  let Z : T → (b : C) → CriticalBlockColumn L b → ℝ :=
    fun t b i => z t (dyadicColumnEquiv L b.1 (b.2,i))
  let a : C → ℝ := fun b => ((2^b.1.val : ℕ):ℝ)^(-d)
  let X : T → C → ℝ := fun t b => a b * norm2 (Z t b)
  let W : T → C → ℝ := fun t b => finiteLp v (Y t b)
  have hpv : p.HolderConjugate v := Real.HolderConjugate.conjExponent hp
  have hv : 0 < v := hpv.symm.pos
  have hp0 : 0 < p := by linarith
  have ha (b : C) : 0 ≤ a b := by dsimp [a]; positivity
  have hW (t : T) : finiteLp v (W t) ≤ 1 := by
    change finiteLp v (fun b => finiteLp v (Y t b)) ≤ 1
    rw [finiteLp_sigma_masses v hv]
    exact (finiteLp_reindex v (criticalVRowEquiv L p q) (y t)).trans_le (hy t)
  have hX (t : T) : finiteLp p (X t) ≤ K := by
    let F : (l : Fin L) → Fin (2^l.val) → ℝ :=
      fun l g => X t ⟨l,g⟩
    have heq : finiteLp p (X t) = finiteLp p (fun l => finiteLp p (F l)) :=
      (finiteLp_sigma_masses p hp0 F).symm
    rw [heq]
    have hh (l : Fin L) : finiteLp p (F l) =
        ((2^l.val : ℕ):ℝ)^(-d) *
        finiteLp p (fun g : Fin (2^l.val) => norm2 (fun i : Fin (2^(2*L-l.val)) =>
          z t (dyadicColumnEquiv L l (g,i)))) := by
      exact finiteLp_scale_nonnegative p _ hp0 (ha ⟨l,⟨0,by positivity⟩⟩) _
    simp only [hh]
    exact V_actual_dyadic_bound L p q hp hpq hq (z t) (hz t)
  have hK : 0 ≤ K := by
    let t : T := Classical.choice inferInstance
    exact le_trans (show 0 ≤ finiteLp p (X t) by unfold finiteLp; positivity) (hX t)
  obtain ⟨E,hEi,hE0,hE,hEb⟩ :=
    gaussian_V_row_block_envelope S M hM e he Y H hH hcard
  let R := Real.sqrt (2/(M:ℝ))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨fun ω => (R*K)*E ω,hEi.const_mul _,?_,?_⟩
  · intro ω t
    have hlocal (b : C) :
        dyadicWeight L p d (1/s0 p q) b.1 * norm2 (Z t b) *
          (∑ j : Fin (S b), Y t b j * ω (e ⟨b,j⟩)) ≤
          R * (X t b * W t b) * E ω := by
      have hweight : dyadicWeight L p d (1/s0 p q) b.1 =
          a b * (S b:ℝ)^(-1/p) := rfl
      rw [hweight]
      calc
        _ ≤ (a b * (S b:ℝ)^(-1/p))*norm2 (Z t b) *
            ((Real.sqrt ((S b/M+1 : ℕ):ℝ)*norm2 (Y t b))*E ω) :=
          mul_le_mul_of_nonneg_left (hE ω b t)
            (mul_nonneg (mul_nonneg (ha b) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (Real.sqrt_nonneg _))
        _ = (X t b) * ((S b:ℝ)^(-1/p) *
            (Real.sqrt ((S b/M+1 : ℕ):ℝ)*norm2 (Y t b))) * E ω := by
          dsimp [X]; ring
        _ ≤ X t b * (R*W t b) * E ω :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (V_chunk_dimension_cancellation p hp (lt_trans hpq hq)
                (S b) M hM (hMS b.1) (Y t b))
              (mul_nonneg (ha b) (Real.sqrt_nonneg _))) (hE0 ω)
        _ = _ := by ring
    change (∑ b : C, dyadicWeight L p d (1/s0 p q) b.1 * norm2 (Z t b) *
      ∑ j : Fin (S b), Y t b j * ω (e ⟨b,j⟩)) ≤ _
    calc
      _ ≤ ∑ b : C, R * (X t b * W t b) * E ω :=
        Finset.sum_le_sum fun b _ => hlocal b
      _ = R * (∑ b : C, X t b * W t b) * E ω := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (hE0 ω)
        apply mul_le_mul_of_nonneg_left _ hR
        exact (finite_lp_holder p v hpv (X t) (W t)).trans
          ((mul_le_mul_of_nonneg_left (hW t)
            (by unfold finiteLp; positivity)).trans (by simpa only [mul_one] using hX t))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hEb (mul_nonneg hR hK)

#print axioms criticalVRowEquiv
#print axioms finiteLp_sigma_masses
#print axioms critical_V_actual_envelope
end Bennett


namespace Bennett
open scoped BigOperators

/-- A linear dimensional cost is absorbed by any positive dyadic
exponential rate, with an explicit constant independent of the level. -/
theorem dyadic_exponential_absorbs_linear (a x : ℝ) (ha : 0 < a) :
    x ≤ (2 : ℝ)^(a*x)/(a*Real.log 2) := by
  have hc : 0 < a*Real.log 2 := mul_pos ha (Real.log_pos (by norm_num))
  apply (le_div_iff₀ hc).2
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
  calc
    x*(a*Real.log 2) = Real.log 2*(a*x) := by ring
    _ ≤ Real.exp (Real.log 2*(a*x)) := by
      linarith [Real.add_one_le_exp (Real.log 2*(a*x))]

/-- A common positive row-chunk size, exponential in L, fits every
actual dyadic row block. The ceiling is taken only once. -/
theorem dyadic_common_row_size (L : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ M : ℕ, 0 < M ∧
      (∀ l : Fin L, M ≤ dyadicRows L σ l) ∧
      (2:ℝ)^((2*σ)*(L:ℝ)) ≤ (M:ℝ) := by
  let P : ℝ := ((2^L : ℕ):ℝ)
  let M := Nat.ceil (P^(2*σ))
  have hP : 0 < P := by dsimp [P]; positivity
  have hceil : P^(2*σ) ≤ (M:ℝ) := Nat.le_ceil _
  have hM : 0 < M := by
    have h : 0 < (M:ℝ) := (Real.rpow_pos_of_pos hP _).trans_le hceil
    exact_mod_cast h
  refine ⟨M,hM,?_,?_⟩
  · intro l
    have hpow : (2:ℕ)^L ≤ 2^(2*L-l.val) :=
      pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
    have hbase : P ≤ ((2^(2*L-l.val) : ℕ):ℝ) := by
      dsimp [P]
      exact_mod_cast hpow
    have h := Real.rpow_le_rpow hP.le hbase (by positivity : 0 ≤ 2*σ)
    unfold dyadicRows
    exact Nat.ceil_mono h
  · have he : P^(2*σ) = (2:ℝ)^((2*σ)*(L:ℝ)) := by
      dsimp [P]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      congr 1
      ring
    rwa [he] at hceil

/-- Uniform logarithmic cost once the logarithm of the total
number of chunks is bounded linearly in the dyadic level. -/
theorem dyadic_common_row_log_ratio (L M : ℕ) (σ B H : ℝ)
    (hσ : 0 < σ) (hM : 0 < M) (hB : 0 ≤ B)
    (hsize : (2:ℝ)^((2*σ)*(L:ℝ)) ≤ (M:ℝ))
    (hH : H ≤ B*(L:ℝ)) :
    H/(M:ℝ) ≤ B/((2*σ)*Real.log 2) := by
  have ha : 0 < 2*σ := by positivity
  have hc : 0 < (2*σ)*Real.log 2 := mul_pos ha (Real.log_pos (by norm_num))
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hL := dyadic_exponential_absorbs_linear (2*σ) (L:ℝ) ha
  have hLM : (L:ℝ) ≤ (M:ℝ)/((2*σ)*Real.log 2) :=
    hL.trans (div_le_div_of_nonneg_right hsize hc.le)
  apply (div_le_iff₀ hm).2
  calc
    H ≤ B*(L:ℝ) := hH
    _ ≤ B*((M:ℝ)/((2*σ)*Real.log 2)) :=
      mul_le_mul_of_nonneg_left hLM hB
    _ = (B/((2*σ)*Real.log 2))*(M:ℝ) := by ring

#print axioms dyadic_exponential_absorbs_linear
#print axioms dyadic_common_row_size
#print axioms dyadic_common_row_log_ratio
end Bennett


namespace Bennett
open scoped BigOperators

/-- A coarse upper bound on each row count suffices, since only
the logarithm of the number of chunks enters the Gaussian estimate. -/
theorem dyadic_rows_upper_pow (L : ℕ) (σ : ℝ) (hσ : 0 < σ)
    (hσ2 : 2*σ ≤ 1) (l : Fin L) :
    dyadicRows L σ l ≤ 2^(2*L+1) := by
  let P : ℝ := ((2^(2*L-l.val) : ℕ):ℝ)
  have hP : 1 ≤ P := by
    dsimp [P]
    have hpos : 0 < (2:ℕ)^(2*L-l.val) := by positivity
    exact_mod_cast (show 1 ≤ (2:ℕ)^(2*L-l.val) by omega)
  have hx : 1 ≤ P^(2*σ) := Real.one_le_rpow hP (by positivity)
  have hp : P^(2*σ) ≤ P := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hP hσ2
  have hnat : (2:ℕ)^(2*L-l.val) ≤ 2^(2*L) :=
    pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.sub_le _ _)
  have hbase : P ≤ ((2^(2*L) : ℕ):ℝ) := by
    dsimp [P]
    exact_mod_cast hnat
  have hc := (ceiling_scale_bounds (P^(2*σ)) hx).2
  have h : (Nat.ceil (P^(2*σ)):ℝ) ≤ ((2^(2*L+1) : ℕ):ℝ) := by
    push_cast
    rw [pow_succ]
    push_cast at hbase
    linarith only [hc,hp,hbase]
  unfold dyadicRows
  exact_mod_cast h

/-- A linear bound on the logarithm of the actual total number of
padded row chunks, independent of the chosen positive chunk size. -/
theorem dyadic_chunk_log_card_bound (L M : ℕ) (hL : 0 < L)
    (σ : ℝ) (hσ : 0 < σ) (hσ2 : 2*σ ≤ 1) :
    Real.log (Fintype.card (Σ b : CriticalBlock L,
      Fin (dyadicRows L σ b.1/M+1)) : ℝ) ≤
      (6*Real.log 2)*(L:ℝ) := by
  classical
  have hlinear (n : ℕ) : n ≤ 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      have hpos : 0 < (2:ℕ)^n := by positivity
      omega
  have hblocks : Fintype.card (CriticalBlock L) ≤ 2^(2*L) := by
    change Fintype.card (Σ l : Fin L, Fin (2^l.val)) ≤ _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _l : Fin L, 2^L := Finset.sum_le_sum fun l _ =>
        pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) l.isLt.le
      _ = L*2^L := by simp
      _ ≤ 2^L*2^L := Nat.mul_le_mul_right _ (hlinear L)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hchunk (b : CriticalBlock L) :
      dyadicRows L σ b.1/M+1 ≤ 2^(2*L+2) := by
    have h := dyadic_rows_upper_pow L σ hσ hσ2 b.1
    have hd := Nat.div_le_self (dyadicRows L σ b.1) M
    have hp : 0 < (2:ℕ)^(2*L+1) := by positivity
    rw [show 2*L+2 = (2*L+1)+1 by omega, pow_succ]
    omega
  let N := Fintype.card (Σ b : CriticalBlock L, Fin (dyadicRows L σ b.1/M+1))
  have hN : N ≤ 2^(6*L) := by
    dsimp [N]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _b : CriticalBlock L, 2^(2*L+2) :=
        Finset.sum_le_sum fun b _ => hchunk b
      _ = Fintype.card (CriticalBlock L)*2^(2*L+2) := by simp
      _ ≤ 2^(2*L)*2^(2*L+2) := Nat.mul_le_mul_right _ hblocks
      _ = 2^(2*L+(2*L+2)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
  have hpos : 0 < N := by
    letI : Nonempty (Σ b : CriticalBlock L, Fin (dyadicRows L σ b.1/M+1)) :=
      ⟨⟨⟨⟨0,hL⟩,⟨0,by positivity⟩⟩,⟨0,Nat.zero_lt_succ _⟩⟩⟩
    exact Fintype.card_pos
  change Real.log (N:ℝ) ≤ _
  have h := Real.log_le_log (show 0 < (N:ℝ) by exact_mod_cast hpos)
    (show (N:ℝ) ≤ ((2^(6*L):ℕ):ℝ) by exact_mod_cast hN)
  push_cast at h
  rw [Real.log_pow] at h
  push_cast at h
  convert h using 1; ring

/-- The two square-root terms in the padded Gaussian bound have
a uniformly bounded product when H/M is uniformly bounded. -/
theorem gaussian_chunk_uniform_factor (M : ℕ) (H C : ℝ)
    (hM : 0 < M) (_hH : 0 ≤ H) (hC : H/(M:ℝ) ≤ C) :
    Real.sqrt (2/(M:ℝ))*(Real.sqrt (M:ℝ)+Real.sqrt (2*H)) ≤
      Real.sqrt 2 + Real.sqrt (4*C) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hA : 0 ≤ 2/(M:ℝ) := by positivity
  rw [mul_add, ← Real.sqrt_mul hA, ← Real.sqrt_mul hA]
  have he : (2/(M:ℝ))*(M:ℝ) = 2 := div_mul_cancel₀ _ hm.ne'
  rw [he, show (2/(M:ℝ))*(2*H) = 4*(H/(M:ℝ)) by ring]
  exact add_le_add_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hC (by norm_num))) _

#print axioms dyadic_rows_upper_pow
#print axioms dyadic_chunk_log_card_bound
#print axioms gaussian_chunk_uniform_factor
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 1500000 in
/-- Uniform V estimate for the actual dyadic process. All chunk
sizes and cardinal logarithms are chosen here; the constant depends
only on p and q, not on L or the finite testing family. -/
theorem critical_V_uniform_envelope (p q : ℝ)
    (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (L : ℕ), 0 < L →
      ∀ {T : Type} [Fintype T] [Nonempty T]
        (y : T → CriticalDyadicRow L p q → ℝ)
        (z : T → Fin (2^(2*L)) → ℝ),
        (∀ t, finiteLp (p/(p-1)) (y t) ≤ 1) →
        (∀ t, finiteLp (s0 p q/(s0 p q-1)) (z t) ≤ 1) →
        ∃ V : (CriticalComparisonIndex L p q → ℝ) → ℝ,
          Integrable V (gaussianProduct (CriticalComparisonIndex L p q)) ∧
          (∀ ω t, (∑ b : CriticalBlock L,
            dyadicWeight L p (1/r0 p q) (1/s0 p q) b.1 *
              norm2 (fun i : CriticalBlockColumn L b => z t (dyadicColumnEquiv L b.1 (b.2,i))) *
              ∑ j : CriticalBlockRow L p q b,
                y t ⟨b.1,b.2,j⟩ * ω (Sum.inr (Sum.inr ⟨b,j⟩))) ≤ V ω) ∧
          (∫ ω, V ω ∂(gaussianProduct (CriticalComparisonIndex L p q))) ≤
            D*(L:ℝ)^(1/p-1/2) := by
  classical
  let σ := 1/s0 p q
  let u := s0 p q/(s0 p q-1)
  let d := 1/r0 p q
  let a := 1/p-1/2
  let B := 6*Real.log 2
  let C := B/((2*σ)*Real.log 2)
  let F := Real.sqrt 2 + Real.sqrt (4*C)
  let A := (1/(1-(2 : ℝ)^(-(p*d))))^(1/p) +
    Real.sqrt 2 * (1/(1-(2 : ℝ)^(-(1/u-1/2))))
  have hs := s0_gt_two hp hpq hq
  have hr := r0_gt_s0 hp hpq hq
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ2 : 2*σ ≤ 1 := by
    dsimp [σ]
    rw [mul_one_div]
    exact (div_le_iff₀ (by linarith : 0 < s0 p q)).2 (by linarith)
  have hd : 0 < d := by dsimp [d]; exact one_div_pos.mpr (by linarith)
  obtain ⟨hu1,hu2,hpu,hdrel,harel⟩ := critical_gaussian_exponent_relations p q hp hpq hq
  change 1 < u at hu1
  change u < 2 at hu2
  change a = d + (1/u-1/2) at harel
  have hδ : 0 < 1/u-1/2 := by
    have h : (1:ℝ)/2 < 1/u :=
      (div_lt_div_iff₀ (by norm_num : (0:ℝ)<2) (by linarith : 0<u)).2 (by linarith)
    linarith
  have hda : d ≤ a := by rw [harel]; exact le_add_of_nonneg_right hδ.le
  have hpd : 0 < p*d := mul_pos (by linarith) hd
  have hA : 0 ≤ A := by
    dsimp [A]
    have h1 := (dyadic_tail_ratio_lt_one (p*d) hpd).2
    have h2 := (dyadic_tail_ratio_lt_one (1/u-1/2) hδ).2
    exact add_nonneg (Real.rpow_nonneg (one_div_nonneg.mpr (by linarith)) _)
      (mul_nonneg (Real.sqrt_nonneg _) (one_div_nonneg.mpr (by linarith)))
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 < B := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨F*A*(3:ℝ)^d+1, by positivity, ?_⟩
  intro L hL T _ _ y z hy hz
  obtain ⟨M,hM,hMS,hsize⟩ := dyadic_common_row_size L σ hσ
  let H := B*(L:ℝ)
  have hL1 : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hH : 0 < H := mul_pos hB (by linarith)
  have hcard := dyadic_chunk_log_card_bound L M hL σ hσ hσ2
  have hratio : H/(M:ℝ) ≤ C :=
    dyadic_common_row_log_ratio L M σ B H hσ hM hB.le hsize le_rfl
  have hfactor := gaussian_chunk_uniform_factor M H C hM hH.le hratio
  obtain ⟨V,hVi,hV,hVb⟩ :=
    critical_V_actual_envelope L p q hL hp hpq hq y z hy hz M hM hMS H hH hcard
  refine ⟨V,hVi,hV,?_⟩
  have hpower : ((2*L+1 : ℕ):ℝ)^d ≤ (3:ℝ)^d*(L:ℝ)^a := by
    have hbase : ((2*L+1 : ℕ):ℝ) ≤ 3*(L:ℝ) := by push_cast; linarith
    calc
      _ ≤ (3*(L:ℝ))^d := Real.rpow_le_rpow (by positivity) hbase hd.le
      _ = (3:ℝ)^d*(L:ℝ)^d := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 hda) (by positivity)
  change (∫ ω, V ω ∂(gaussianProduct (CriticalComparisonIndex L p q))) ≤
    (F*A*(3:ℝ)^d+1)*(L:ℝ)^a
  calc
    _ ≤ (Real.sqrt (2/(M:ℝ))*(A*((2*L+1 : ℕ):ℝ)^d)) *
        (Real.sqrt (M:ℝ)+Real.sqrt (2*H)) := hVb
    _ = (Real.sqrt (2/(M:ℝ))*(Real.sqrt (M:ℝ)+Real.sqrt (2*H))) *
        (A*((2*L+1 : ℕ):ℝ)^d) := by ring
    _ ≤ F*(A*((2*L+1 : ℕ):ℝ)^d) :=
      mul_le_mul_of_nonneg_right hfactor (mul_nonneg hA (by positivity))
    _ ≤ F*(A*((3:ℝ)^d*(L:ℝ)^a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpower hA) hF
    _ ≤ _ := by
      have h : 0 ≤ (L:ℝ)^a := by positivity
      linarith only [h, show F*(A*((3:ℝ)^d*(L:ℝ)^a)) =
        (F*A*(3:ℝ)^d)*(L:ℝ)^a by ring,
        show (F*A*(3:ℝ)^d+1)*(L:ℝ)^a =
        (F*A*(3:ℝ)^d)*(L:ℝ)^a+(L:ℝ)^a by ring]

#print axioms critical_V_uniform_envelope
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The finest block is exponentially large in the number of levels;
its inverse power absorbs both square-root overhead terms in U. -/
theorem finest_U_sqrt_overhead (L : ℕ) (k : Fin L) (σ : ℝ)
    (hσ : 0 < σ) :
    Real.sqrt (L:ℝ) ≤ Real.sqrt (1/(2*σ*Real.log 2)) *
      ((2^(2*L-k.val) : ℕ):ℝ)^σ := by
  let P : ℝ := ((2^(2*L-k.val) : ℕ):ℝ)
  let C : ℝ := 1/(2*σ*Real.log 2)
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hpow : (2:ℕ)^L ≤ 2^(2*L-k.val) :=
    pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
  have hbase : ((2^L : ℕ):ℝ) ≤ P := by dsimp [P]; exact_mod_cast hpow
  have he : (2:ℝ)^(2*σ*(L:ℝ)) = ((2^L : ℕ):ℝ)^(2*σ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    ring
  have hL := dyadic_exponential_absorbs_linear (2*σ) (L:ℝ) (by positivity)
  rw [he] at hL
  have hbound : (L:ℝ) ≤ C * P^(2*σ) := by
    calc
      _ ≤ ((2^L : ℕ):ℝ)^(2*σ)/(2*σ*Real.log 2) := hL
      _ ≤ P^(2*σ)/(2*σ*Real.log 2) :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hbase (by positivity)) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hs := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_mul hC.le, Real.sqrt_eq_rpow (P^(2*σ)),
    ← Real.rpow_mul hP.le, show 2*σ*(1/2:ℝ) = σ by ring] at hs
  exact hs

set_option maxHeartbeats 1500000 in
/-- Uniform U estimate for the actual process: the Gaussian moment
is fixed by p,q and the two finite-dimensional overhead terms
are absorbed by the exponentially large finest block. -/
theorem critical_U_uniform_envelope (p q : ℝ)
    (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (L : ℕ), 0 < L →
      ∀ {T : Type} [Fintype T] [Nonempty T]
        (y : T → CriticalDyadicRow L p q → ℝ)
        (z : T → Fin (2^(2*L)) → ℝ),
        (∀ t, finiteLp (p/(p-1)) (y t) ≤ 1) →
        (∀ t, finiteLp (s0 p q/(s0 p q-1)) (z t) ≤ 1) →
        ∃ U : (CriticalComparisonIndex L p q → ℝ) → ℝ,
          Integrable U (gaussianProduct (CriticalComparisonIndex L p q)) ∧
          (∀ ω t, (∑ b : CriticalBlock L,
            dyadicWeight L p (1/r0 p q) (1/s0 p q) b.1 *
              norm2 (fun m : CriticalBlockRow L p q b => y t ⟨b.1,b.2,m⟩) *
              ∑ i : CriticalBlockColumn L b,
                z t (dyadicColumnEquiv L b.1 (b.2,i)) *
                  ω (Sum.inr (Sum.inl ⟨b,i⟩))) ≤ U ω) ∧
          (∫ ω, U ω ∂(gaussianProduct (CriticalComparisonIndex L p q))) ≤
            D*(L:ℝ)^(1/p-1/2) := by
  classical
  let σ := 1/s0 p q
  let m := ∫ x : ℝ, |x|^(s0 p q) ∂(gaussianReal 0 1)
  let C := Real.sqrt (1/(2*σ*Real.log 2))
  let F := Real.sqrt (2*Real.log 2)
  have hs := s0_gt_two hp hpq hq
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hm : 0 ≤ m := by
    dsimp [m]
    exact integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) _
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  refine ⟨C+m^σ+F*C+1, by positivity, ?_⟩
  intro L hL T _ _ y z hy hz
  let k : Fin L := ⟨L-1,by omega⟩
  have hk (l : Fin L) : l.val ≤ k.val := by dsimp [k]; omega
  let H := Real.log 2*(L:ℝ)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH : 0 < H := mul_pos hlog (by exact_mod_cast hL)
  have hcard : Real.log ((2^k.val : ℕ):ℝ) ≤ H := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    dsimp [H]
    have hkl : (k.val:ℝ) ≤ (L:ℝ) := by exact_mod_cast k.isLt.le
    calc
      _ ≤ (L:ℝ)*Real.log 2 := mul_le_mul_of_nonneg_right hkl hlog.le
      _ = _ := by ring
  obtain ⟨U,hUi,hU,hUb⟩ :=
    critical_U_actual_envelope L p q hp hpq hq k hk y z hy hz H hH hcard
  refine ⟨U,hUi,hU,?_⟩
  let P : ℝ := ((2^(2*L-k.val) : ℕ):ℝ)
  let K : ℝ := (L:ℝ)^(1/p-1/2)
  have hP : 0 < P := by dsimp [P]; positivity
  have hPσ : 0 < P^σ := Real.rpow_pos_of_pos hP _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfirst : Real.sqrt (L:ℝ) ≤ C*P^σ :=
    finest_U_sqrt_overhead L k σ hσ
  have hthird : Real.sqrt (2*H) ≤ (F*C)*P^σ := by
    have he : 2*H = (2*Real.log 2)*(L:ℝ) := by dsimp [H]; ring
    rw [he,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.log 2)]
    change F*Real.sqrt (L:ℝ) ≤ _
    calc
      _ ≤ F*(C*P^σ) := mul_le_mul_of_nonneg_left hfirst hF
      _ = _ := by ring
  have hmiddle : (P*m)^σ = m^σ*P^σ := by
    rw [Real.mul_rpow hP.le hm,mul_comm]
  change (∫ ω, U ω ∂(gaussianProduct (CriticalComparisonIndex L p q))) ≤
    (C+m^σ+F*C+1)*K
  calc
    _ ≤ (K/P^σ)*(Real.sqrt (L:ℝ)+(P*m)^σ+Real.sqrt (2*H)) := hUb
    _ ≤ (K/P^σ)*((C+m^σ+F*C)*P^σ) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hK hPσ.le)
      rw [hmiddle,add_mul,add_mul]
      exact add_le_add (add_le_add hfirst le_rfl) hthird
    _ = (C+m^σ+F*C)*K := by field_simp [hPσ.ne']; ring
    _ ≤ _ := by
      calc
        _ ≤ (C+m^σ+F*C)*K + K := le_add_of_nonneg_right hK
        _ = _ := by ring

#print axioms finest_U_sqrt_overhead
#print axioms critical_U_uniform_envelope
end Bennett


namespace Bennett
open scoped BigOperators
open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 1500000 in
/-- The uniform bound for the original rectangular Gaussian maximum.
The support identity and actual block comparison leave no additional
Gaussian estimates as hypotheses. -/
theorem critical_gaussian_uniform_maximum (p q : ℝ)
    (hp : 1 < p) (hpq : p < q) (hq : q < 2) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (y : CriticalDyadicSigns L p q → CriticalDyadicRow L p q → ℝ)
        (z : CriticalDyadicSigns L p q → Fin (2^(2*L)) → ℝ),
        (∀ t, finiteLp (p/(p-1)) (y t) ≤ 1) →
        (∀ t, finiteLp (s0 p q/(s0 p q-1)) (z t) ≤ 1) →
        (∫ ω, gaussianFiniteTestMaximum
          (fun t => criticalGaussianTest L p q (y t) (z t)) ω
          ∂(gaussianProduct (CriticalGaussianCoordinate L p q))) ≤
          (D*(L:ℝ)^(1/p-1/2)) *
          (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) := by
  classical
  obtain ⟨DU,hDU,hU⟩ := critical_U_uniform_envelope p q hp hpq hq
  obtain ⟨DV,hDV,hV⟩ := critical_V_uniform_envelope p q hp hpq hq
  let m := ∫ x : ℝ, |x| ∂(gaussianReal 0 1)
  have hm : 0 < m := gaussian_first_abs_moment_pos
  refine ⟨(DU+DV)/m, div_pos (add_pos hDU hDV) hm, ?_⟩
  intro L hL y z hy hz
  letI : Nonempty (CriticalDyadicSigns L p q) := ⟨fun _ _ _ _ => false⟩
  letI : Nonempty (CriticalComparisonIndex L p q) :=
    ⟨Sum.inr (Sum.inl ⟨⟨⟨0,hL⟩,⟨0,by positivity⟩⟩,⟨0,by positivity⟩⟩)⟩
  obtain ⟨U,hUi,hu,hUb⟩ := hU L hL y z hy hz
  obtain ⟨V,hVi,hv,hVb⟩ := hV L hL y z hy hz
  rw [critical_supported_maximum_identity L p q y z]
  have H := gaussian_actual_block_maximum_le_envelopes
    (I := CriticalBlockColumn L) (J := CriticalBlockRow L p q)
    (fun b : CriticalBlock L => dyadicWeight L p (1/r0 p q) (1/s0 p q) b.1)
    (fun t b i => z t (dyadicColumnEquiv L b.1 (b.2,i)))
    (fun t b j => y t ⟨b.1,(b.2,j)⟩)
    U V hUi hVi hu hv
  calc
    _ ≤ (∫ ω, U ω ∂(gaussianProduct (CriticalComparisonIndex L p q))) +
      ∫ ω, V ω ∂(gaussianProduct (CriticalComparisonIndex L p q)) := H
    _ ≤ DU*(L:ℝ)^(1/p-1/2)+DV*(L:ℝ)^(1/p-1/2) :=
      add_le_add hUb hVb
    _ = ((DU+DV)/m*(L:ℝ)^(1/p-1/2))*m := by
      field_simp [hm.ne']; ring

/-- Bennett's endpoint non-summability in both scalar fields.
There are no remaining conditional analytic bounds in the statement. -/
theorem bennett_conjecture_7_5 (p q : ℝ)
    (hp : 1 < p) (hpq : p < q) (hq : q < 2)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    (¬ RealInclusionSummingSup p q (r0 p q) (s0 p q) hpq.le) ∧
    (¬ ComplexInclusionSummingSup p q (r0 p q) (s0 p q) hpq.le) := by
  obtain ⟨D,hD,hgauss⟩ := critical_gaussian_uniform_maximum p q hp hpq hq
  exact bennett_both_endpoints_of_gaussian_tests p q hp hpq hq D hD hgauss

#print axioms critical_gaussian_uniform_maximum
#print axioms bennett_conjecture_7_5
end Bennett
