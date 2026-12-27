import LPChunks.PartialColoringSigns
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped BigOperators

namespace PTColoring

/-- A single common alphabet of fair signs is used at every state.
A shorter orthonormal basis may be padded by zero vectors. -/
noncomputable def lmFairWeight (n : ℕ) (p : lmPath Bool n) : ℝ :=
  lmPathWeight (fun _ => (1:ℝ)/2) n p

noncomputable def lmSignedVector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : ℕ → E) : (n : ℕ) → lmPath Bool n → E
  | 0, _ => 0
  | n+1, p => lmSign p.1 • a n + lmSignedVector a n p.2

theorem lm_fair_weight_nonneg (n : ℕ) (p : lmPath Bool n) :
    0 ≤ lmFairWeight n p :=
  lm_path_weight_nonneg (fun _ : Bool => (1:ℝ)/2)
    (fun _ => by norm_num) n p

theorem lm_fair_weight_total (n : ℕ) :
    (∑ p : lmPath Bool n, lmFairWeight n p) = 1 := by
  apply lm_path_weight_total
  rw [Fintype.sum_bool]
  norm_num

/-- The scalar recursive sign expectation is precisely the finite
law of a signed vector tested against any fixed normal. -/
theorem lm_signed_vector_average {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ℕ → E) (v : E)
    (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (∑ p : lmPath Bool n, lmFairWeight n p *
      f (x+@inner ℝ E _ (lmSignedVector a n p) v)) =
    lmSignAverage (fun k => @inner ℝ E _ (a k) v) f n x := by
  classical
  induction n generalizing x with
  | zero => simp [lmFairWeight, lmPath, lmPathWeight, lmSignedVector,
      lmPathFintype, lmSignAverage]
  | succ n ih =>
    change (∑ p : Bool × lmPath Bool n,
      ((1:ℝ)/2 * lmFairWeight n p.2) *
        f (x+@inner ℝ E _ (lmSign p.1 • a n + lmSignedVector a n p.2) v)) = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [lmSign, if_true, if_false, show ¬ false = true by decide,
      inner_add_left, real_inner_smul_left, one_mul, neg_one_mul]
    have hplus : (∑ p : lmPath Bool n, ((1:ℝ)/2*lmFairWeight n p)*
        f (x+(@inner ℝ E _ (a n) v + @inner ℝ E _ (lmSignedVector a n p) v))) =
        (1:ℝ)/2*lmSignAverage (fun k => @inner ℝ E _ (a k) v) f n
          (x+@inner ℝ E _ (a n) v) := by
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [← add_assoc]
      ring
    have hminus : (∑ p : lmPath Bool n, ((1:ℝ)/2*lmFairWeight n p)*
        f (x+(-@inner ℝ E _ (a n) v + @inner ℝ E _ (lmSignedVector a n p) v))) =
        (1:ℝ)/2*lmSignAverage (fun k => @inner ℝ E _ (a k) v) f n
          (x-@inner ℝ E _ (a n) v) := by
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [← add_assoc, ← sub_eq_add_neg]
      ring
    rw [hplus]
    simp only [show (if false = true then (1 : ℝ) else -1) = -1 from rfl, neg_one_mul]
    rw [hminus, lmSignAverage]
    ring

/-- Mean zero for every scalar test of the common sign increment. -/
theorem lm_signed_vector_centered {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ℕ → E) (v : E) (n : ℕ) :
    (∑ p : lmPath Bool n, lmFairWeight n p *
      @inner ℝ E _ (lmSignedVector a n p) v) = 0 := by
  have h := lm_signed_vector_average a v (fun x => x) n 0
  rw [lm_sign_mean] at h
  simpa only [zero_add] using h

/-- The actual finite sign law satisfies the conditional MGF bound,
with variance measured by the squared coefficients. -/
theorem lm_signed_vector_mgf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ℕ → E) (v : E) (n : ℕ) (t : ℝ) :
    (∑ p : lmPath Bool n, lmFairWeight n p *
      Real.exp (t*@inner ℝ E _ (lmSignedVector a n p) v)) ≤
    Real.exp ((t^2/2)*(∑ k ∈ Finset.range n, (@inner ℝ E _ (a k) v)^2)) := by
  have h := lm_signed_vector_average a v (fun x => Real.exp (t*x)) n 0
  have hb := lm_sign_mgf_bound (fun k => @inner ℝ E _ (a k) v) t n 0
  rw [← h] at hb
  simpa only [zero_add, mul_zero] using hb

/-- If each direction is orthogonal to a normal, the actual signed
increment is orthogonal to that normal on every path. -/
theorem lm_signed_vector_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ℕ → E) (v : E) (n : ℕ)
    (h : ∀ k < n, @inner ℝ E _ (a k) v = 0) (p : lmPath Bool n) :
    @inner ℝ E _ (lmSignedVector a n p) v = 0 := by
  induction n with
  | zero => simp [lmSignedVector]
  | succ n ih =>
    change @inner ℝ E _ (lmSign p.1 • a n + lmSignedVector a n p.2) v = 0
    rw [inner_add_left, real_inner_smul_left, h n (Nat.lt_succ_self n),
      ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n))) p.2,
      mul_zero, add_zero]

/-- Orthogonal bases of the free space exist in exactly the required
dimension, by Mathlib's finite-dimensional orthonormal basis theorem. -/
theorem lm_free_basis_exists {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Submodule ℝ E) :
    Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K) :=
  ⟨stdOrthonormalBasis ℝ K⟩

#print axioms lm_fair_weight_nonneg
#print axioms lm_fair_weight_total
#print axioms lm_signed_vector_average
#print axioms lm_signed_vector_centered
#print axioms lm_signed_vector_mgf
#print axioms lm_signed_vector_orthogonal
#print axioms lm_free_basis_exists


/-- A fair sign has absolute value and squared value one. -/
theorem lm_sign_abs (p : Bool) : |lmSign p| = 1 := by
  cases p <;> norm_num [lmSign]

/-- Pad a finite family with zero vectors, to use a single fixed
sign alphabet even when the free dimension depends on the state. -/
noncomputable def lmPad {E : Type*} [Zero E] {d : ℕ}
    (b : Fin d → E) (k : ℕ) : E :=
  if h : k < d then b ⟨k,h⟩ else 0

theorem lm_pad_on_index {E : Type*} [Zero E] {d : ℕ}
    (b : Fin d → E) (i : Fin d) : lmPad b i.val = b i := by
  simp [lmPad, i.isLt]

theorem lm_pad_outside {E : Type*} [Zero E] {d : ℕ}
    (b : Fin d → E) (k : ℕ) (hk : d ≤ k) : lmPad b k = 0 := by
  simp [lmPad, not_lt_of_ge hk]

/-- The padded orthonormal family remains pairwise orthogonal. -/
theorem lm_pad_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E)
    (hb : Orthonormal ℝ b) (i j : ℕ) (hij : i ≠ j) :
    @inner ℝ E _ (lmPad b i) (lmPad b j) = 0 := by
  by_cases hi : i < d
  · by_cases hj : j < d
    · simp only [lmPad, dif_pos hi, dif_pos hj]
      exact hb.inner_eq_zero (fun h => hij (congrArg Fin.val h))
    · simp [lmPad, hi, hj]
  · simp [lmPad, hi]

/-- Padded sums of a function vanishing at zero coincide with the
sum over the original finite index type. -/
theorem lm_pad_sum {E : Type*} [Zero E] {d N : ℕ}
    (b : Fin d → E) (h : d ≤ N) (f : E → ℝ) (hf : f 0 = 0) :
    (∑ k ∈ Finset.range N, f (lmPad b k)) = ∑ i : Fin d, f (b i) := by
  have hs : (∑ k ∈ Finset.range d, f (lmPad b k)) =
      ∑ k ∈ Finset.range N, f (lmPad b k) := by
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    rw [lm_pad_outside b k (Nat.le_of_not_gt (fun hlt => hk (Finset.mem_range.mpr hlt))), hf]
  rw [← hs, ← Fin.sum_univ_eq_sum_range (fun k => f (lmPad b k))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lm_pad_on_index]

/-- Exact energy for the actual recursively defined signed vector.
Only pairwise orthogonality of the directions is required. -/
theorem lm_signed_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ℕ → E)
    (horth : ∀ i j : ℕ, i ≠ j → @inner ℝ E _ (a i) (a j) = 0)
    (n : ℕ) (p : lmPath Bool n) :
    ‖lmSignedVector a n p‖^2 = ∑ k ∈ Finset.range n, ‖a k‖^2 := by
  induction n with
  | zero => simp [lmSignedVector]
  | succ n ih =>
    have hcross : @inner ℝ E _ (lmSignedVector a n p.2) (a n) = 0 :=
      lm_signed_vector_orthogonal a (a n) n
        (fun k hk => horth k n (ne_of_lt hk)) p.2
    have hcross' : @inner ℝ E _ (a n) (lmSignedVector a n p.2) = 0 := by
      rw [real_inner_comm (lmSignedVector a n p.2) (a n), hcross]
    change ‖lmSign p.1 • a n + lmSignedVector a n p.2‖^2 = _
    rw [norm_add_sq_real, real_inner_smul_left, hcross', mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, lm_sign_abs, one_mul,
      ih p.2, Finset.sum_range_succ]
    ring

/-- Exact dimension energy, for every sign path on the common
alphabet. There is no trace or expectation identity left to assume. -/
theorem lm_padded_basis_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d N : ℕ} (b : Fin d → E)
    (hb : Orthonormal ℝ b) (hd : d ≤ N) (p : lmPath Bool N) :
    ‖lmSignedVector (lmPad b) N p‖^2 = (d : ℝ) := by
  rw [lm_signed_energy (lmPad b) (lm_pad_orthogonal b hb)]
  rw [lm_pad_sum b hd (fun x => ‖x‖^2) (by simp)]
  simp [hb.norm_eq_one]

/-- Bessel's inequality transfers to the same common alphabet. -/
theorem lm_padded_basis_variance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d N : ℕ} (b : Fin d → E)
    (hb : Orthonormal ℝ b) (hd : d ≤ N) (v : E) :
    (∑ k ∈ Finset.range N, (@inner ℝ E _ (lmPad b k) v)^2) ≤ ‖v‖^2 := by
  rw [lm_pad_sum b hd (fun x => (@inner ℝ E _ x v)^2) (by simp)]
  exact lm_direction_variance b hb v

/-- The one-step norm bound follows directly from exact energy and
does not depend on the number of previously frozen constraints. -/
theorem lm_padded_basis_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d N : ℕ} (b : Fin d → E)
    (hb : Orthonormal ℝ b) (hd : d ≤ N) (p : lmPath Bool N) :
    ‖lmSignedVector (lmPad b) N p‖ ≤ Real.sqrt (N : ℝ) := by
  have he := lm_padded_basis_energy b hb hd p
  have hc : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hd
  have hs := Real.sq_sqrt (show 0 ≤ (N : ℝ) by positivity)
  by_contra hn
  have hgt := lt_of_not_ge hn
  have hp : 0 < ‖lmSignedVector (lmPad b) N p‖-Real.sqrt (N : ℝ) :=
    sub_pos.mpr hgt
  have hplus : 0 < ‖lmSignedVector (lmPad b) N p‖+Real.sqrt (N : ℝ) :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_lt (Real.sqrt_nonneg _) hgt) (Real.sqrt_nonneg _)
  nlinarith only [he,hc,hs,mul_pos hp hplus]

/-- Uniform conditional MGF for a unit normal, on the very same
finite alphabet that gives the exact increment energy. -/
theorem lm_padded_basis_mgf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d N : ℕ} (b : Fin d → E)
    (hb : Orthonormal ℝ b) (hd : d ≤ N) (v : E)
    (hv : ‖v‖ ≤ 1) (t : ℝ) :
    (∑ p : lmPath Bool N, lmFairWeight N p *
      Real.exp (t*@inner ℝ E _ (lmSignedVector (lmPad b) N p) v)) ≤
      Real.exp (t^2/2) := by
  apply (lm_signed_vector_mgf (lmPad b) v N t).trans
  apply Real.exp_le_exp.mpr
  have hvar := lm_padded_basis_variance b hb hd v
  have hsq : ‖v‖^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (norm_nonneg v), hv]
  have hh := mul_le_mul_of_nonneg_left (hvar.trans hsq)
    (show 0 ≤ t^2/2 by positivity)
  simpa only [mul_one] using hh

#print axioms lm_sign_abs
#print axioms lm_pad_on_index
#print axioms lm_pad_outside
#print axioms lm_pad_orthogonal
#print axioms lm_pad_sum
#print axioms lm_signed_energy
#print axioms lm_padded_basis_energy
#print axioms lm_padded_basis_variance
#print axioms lm_padded_basis_norm
#print axioms lm_padded_basis_mgf



/-- A nonnegative finite law preserves pointwise order under
arbitrarily many transitions. -/
theorem lm_walk_average_mono {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (f g : X → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hfg : ∀ x, f x ≤ g x)
    (n : ℕ) (x : X) :
    lmWalkAverage w next f n x ≤ lmWalkAverage w next g n x := by
  induction n generalizing x with
  | zero => exact hfg x
  | succ n ih =>
    rw [lmWalkAverage, lmWalkAverage]
    exact Finset.sum_le_sum (fun b _ =>
      mul_le_mul_of_nonneg_left (ih (next x b)) (hw b))

/-- Increasing quantities at the level of a single transition
remain increasing in expectation. -/
theorem lm_walk_average_increasing {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (f : X → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hs : (∑ b, w b) = 1)
    (hstep : ∀ x b, f x ≤ f (next x b))
    (n : ℕ) (x : X) :
    f x ≤ lmWalkAverage w next f n x := by
  have h := lm_walk_additive_drift w next f 0 hw hs (fun y => by
    rw [add_zero]
    calc
      f y = ∑ b, w b*f y := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun b _ =>
        mul_le_mul_of_nonneg_left (hstep y b) (hw b))) n x
  simpa only [mul_zero, add_zero] using h

/-- Finite expectation of a sum of functions is additive. -/
theorem lm_walk_average_add {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (f g : X → ℝ)
    (n : ℕ) (x : X) :
    lmWalkAverage w next (fun y => f y+g y) n x =
      lmWalkAverage w next f n x+lmWalkAverage w next g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [lmWalkAverage, ih, mul_add, Finset.sum_add_distrib]

/-- Multiplication by a constant commutes with finite expectation. -/
theorem lm_walk_average_scale {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (f : X → ℝ)
    (c : ℝ) (n : ℕ) (x : X) :
    lmWalkAverage w next (fun y => c*f y) n x =
      c*lmWalkAverage w next f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [lmWalkAverage, ih]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

/-- A pathwise invariant propagates to the explicit terminal state. -/
theorem lm_path_invariant {X B : Type*}
    (next : X → B → X) (P : X → Prop)
    (hstep : ∀ x b, P x → P (next x b))
    (n : ℕ) (x : X) (p : lmPath B n) (hx : P x) :
    P (lmPathEnd next n x p) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (next x p.1) p.2 (hstep x p.1 hx)

/-- Global energy accounting without a time-indexed filtration.
The terminal expected number of frozen constraints controls all
earlier free dimensions. -/
theorem lm_walk_energy_count {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (energy active : X → ℝ)
    (M step : ℝ) (hstep : 0 ≤ step)
    (hw : ∀ b, 0 ≤ w b) (hs : (∑ b, w b) = 1)
    (ha : ∀ x b, active x ≤ active (next x b))
    (he : ∀ x, energy x+step*(M-active x) ≤
      ∑ b, w b*energy (next x b))
    (n : ℕ) (x : X) :
    energy x+(n : ℝ)*step*M ≤
      lmWalkAverage w next energy n x+
        (n : ℝ)*step*lmWalkAverage w next active n x := by
  induction n generalizing x with
  | zero => simp [lmWalkAverage]
  | succ n ih =>
    have hsum : (∑ b, w b*(energy (next x b)+(n : ℝ)*step*M)) ≤
        ∑ b, w b*(lmWalkAverage w next energy n (next x b)+
          (n : ℝ)*step*lmWalkAverage w next active n (next x b)) :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (ih (next x b)) (hw b))
    have hl : (∑ b, w b*(energy (next x b)+(n : ℝ)*step*M)) =
        (∑ b, w b*energy (next x b))+(n : ℝ)*step*M := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
    have hr : (∑ b, w b*(lmWalkAverage w next energy n (next x b)+
          (n : ℝ)*step*lmWalkAverage w next active n (next x b))) =
        lmWalkAverage w next energy (n+1) x+
          (n : ℝ)*step*lmWalkAverage w next active (n+1) x := by
      rw [lmWalkAverage, lmWalkAverage, Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hl,hr] at hsum
    have hactive := lm_walk_average_increasing w next active hw hs ha (n+1) x
    have hmult := mul_le_mul_of_nonneg_left hactive hstep
    have hlocal := he x
    rw [Nat.cast_succ]
    nlinarith only [hsum,hmult,hlocal]

#print axioms lm_walk_average_mono
#print axioms lm_walk_average_increasing
#print axioms lm_walk_average_add
#print axioms lm_walk_average_scale
#print axioms lm_path_invariant
#print axioms lm_walk_energy_count

end PTColoring

