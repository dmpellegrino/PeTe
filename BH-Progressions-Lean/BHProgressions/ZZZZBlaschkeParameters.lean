import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! An explicit eighth-power subsequence for the Blaschke–Fejér witness.
With m=n^8, use h=n^6 and R=n^5. The numerical lower bound exceeds
one for n≥8, avoiding a limit argument for the existential conclusion. -/
namespace BHProgressions.BlaschkeParameters

def degree (n : ℕ) : ℕ := n^8
def width (n : ℕ) : ℕ := n^6
def dimension (n : ℕ) : ℕ := degree n - width n
noncomputable def radius (n : ℕ) : ℝ := (n:ℝ)^5
noncomputable def exponent (n : ℕ) : ℝ :=
  2*(degree n:ℝ)/((degree n:ℝ)+1)
noncomputable def lower (n : ℕ) : ℝ :=
  (1-2*(dimension n:ℝ)/(radius n)^2) *
  (1-radius n/((width n:ℝ)+1)) ^ exponent n *
  (2:ℝ) ^ ((2*(dimension n:ℝ)-radius n)/((degree n:ℝ)+1))

theorem width_pos (n : ℕ) (hn : 8 ≤ n) : 0 < width n := by
  unfold width
  exact pow_pos (by omega) _

theorem width_le_degree (n : ℕ) (hn : 8 ≤ n) : width n ≤ degree n := by
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have h := pow_le_pow_right₀ hnR (show 6 ≤ 8 by decide)
  unfold width degree
  exact_mod_cast h

theorem degree_factor (n : ℕ) :
    (degree n:ℝ) = (width n:ℝ)*(n:ℝ)^2 := by
  simp only [degree, width, Nat.cast_pow]
  ring

theorem radius_factor (n : ℕ) :
    (width n:ℝ) = (n:ℝ)*radius n := by
  simp only [width, radius, Nat.cast_pow]
  ring

theorem radius_sq_factor (n : ℕ) :
    (radius n)^2 = (degree n:ℝ)*(n:ℝ)^2 := by
  simp only [radius, degree, Nat.cast_pow]
  ring

theorem sum_dimension_width (n : ℕ) (hn : 8 ≤ n) :
    dimension n + width n = degree n := by
  exact Nat.sub_add_cancel (width_le_degree n hn)

theorem dimension_cast (n : ℕ) (hn : 8 ≤ n) :
    (dimension n:ℝ) = (degree n:ℝ)-(width n:ℝ) := by
  exact Nat.cast_sub (width_le_degree n hn)

theorem n_sq_ge (n : ℕ) (hn : 8 ≤ n) : (64:ℝ) ≤ (n:ℝ)^2 := by
  have hnR : (8:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (show 0≤(n:ℝ)+8 by positivity)]

theorem degree_ge_width64 (n : ℕ) (hn : 8 ≤ n) :
    64*(width n:ℝ) ≤ (degree n:ℝ) := by
  rw [degree_factor]
  calc
    _ = (width n:ℝ)*64 := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (n_sq_ge n hn) (show 0≤(width n:ℝ) by positivity)

theorem width_lt_dimension (n : ℕ) (hn : 8 ≤ n) : width n < dimension n := by
  have hw : (1:ℝ) ≤ (width n:ℝ) := by
    exact_mod_cast (width_pos n hn)
  have h := degree_ge_width64 n hn
  have hc := dimension_cast n hn
  have hh : (width n:ℝ)<(dimension n:ℝ) := by linarith
  exact_mod_cast hh

theorem dimension_ge_two (n : ℕ) (hn : 8 ≤ n) : 2 ≤ dimension n := by
  have hw := width_pos n hn
  have hd := width_lt_dimension n hn
  omega

theorem radius_pos (n : ℕ) (hn : 8 ≤ n) : 0 < radius n := by
  unfold radius
  have : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  positivity

theorem radius_le_width (n : ℕ) (hn : 8 ≤ n) :
    radius n ≤ (width n:ℝ) := by
  rw [radius_factor]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hn1 (radius_pos n hn).le

theorem mass_loss_bound (n : ℕ) (hn : 8 ≤ n) :
    2*(dimension n:ℝ)/(radius n)^2 ≤ 1/32 := by
  have hr := radius_pos n hn
  apply (div_le_iff₀ (pow_pos hr 2)).2
  have hD : (dimension n:ℝ) ≤ (degree n:ℝ) := by
    rw [dimension_cast n hn]
    linarith [show 0≤(width n:ℝ) by positivity]
  rw [radius_sq_factor]
  have h := mul_le_mul_of_nonneg_left (n_sq_ge n hn)
    (show 0≤(degree n:ℝ) by positivity)
  linarith

theorem weight_loss_bound (n : ℕ) (hn : 8 ≤ n) :
    radius n/((width n:ℝ)+1) ≤ 1/8 := by
  apply (div_le_iff₀ (show 0<(width n:ℝ)+1 by positivity)).2
  have hnR : (8:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_right hnR (radius_pos n hn).le
  rw [radius_factor]
  linarith

theorem entropy_exponent_ge_one (n : ℕ) (hn : 8 ≤ n) :
    1 ≤ (2*(dimension n:ℝ)-radius n)/((degree n:ℝ)+1) := by
  apply (le_div_iff₀ (show 0<(degree n:ℝ)+1 by positivity)).2
  have hw : (1:ℝ) ≤ (width n:ℝ) := by exact_mod_cast (width_pos n hn)
  have h := degree_ge_width64 n hn
  have hr := radius_le_width n hn
  rw [dimension_cast n hn]
  linarith

theorem exponent_le_two (n : ℕ) : exponent n ≤ 2 := by
  unfold exponent
  apply (div_le_iff₀ (show 0<(degree n:ℝ)+1 by positivity)).2
  linarith

theorem exponent_pos (n : ℕ) (hn : 8 ≤ n) : 0 < exponent n := by
  have hm : 0<degree n := by unfold degree; exact pow_pos (by omega) _
  unfold exponent
  positivity

theorem lower_gt_one (n : ℕ) (hn : 8 ≤ n) : 1 < lower n := by
  let a : ℝ := 1-2*(dimension n:ℝ)/(radius n)^2
  let w : ℝ := 1-radius n/((width n:ℝ)+1)
  let t : ℝ := (2*(dimension n:ℝ)-radius n)/((degree n:ℝ)+1)
  have ha : (31/32:ℝ) ≤ a := by dsimp [a]; linarith [mass_loss_bound n hn]
  have hw : (7/8:ℝ) ≤ w := by dsimp [w]; linarith [weight_loss_bound n hn]
  have hpow : (7/8:ℝ)^2 ≤ w ^ exponent n := by
    calc
      _ = Real.rpow (7/8:ℝ) 2 := (Real.rpow_natCast _ 2).symm
      _ ≤ Real.rpow (7/8:ℝ) (exponent n) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (exponent_le_two n)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hw (exponent_pos n hn).le
  have htwo : (2:ℝ) ≤ (2:ℝ)^t := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) (entropy_exponent_ge_one n hn)
  have h0 : 0 ≤ a := (show (0:ℝ) ≤ 31/32 by norm_num).trans ha
  have h1 : 0 ≤ w^exponent n := Real.rpow_nonneg
    ((show (0:ℝ) ≤ 7/8 by norm_num).trans hw) _
  change 1 < a*(w^exponent n)*(2:ℝ)^t
  calc
    (1:ℝ) < (31/32)*(7/8)^2*2 := by norm_num
    _ ≤ _ := mul_le_mul
      (mul_le_mul ha hpow (by positivity) h0) htwo (by norm_num) (mul_nonneg h0 h1)

theorem arbitrarily_large_degree (M : ℕ) :
    ∃ n : ℕ, 8 ≤ n ∧ M ≤ degree n := by
  refine ⟨max M 8, le_max_right _ _, ?_⟩
  have hn : (1:ℝ) ≤ ((max M 8:ℕ):ℝ) := by exact_mod_cast (show 1≤max M 8 by omega)
  have h := pow_le_pow_right₀ hn (show 1≤8 by decide)
  rw [pow_one] at h
  have hn' : max M 8 ≤ degree (max M 8) := by unfold degree; exact_mod_cast h
  exact (le_max_left M 8).trans hn'

end BHProgressions.BlaschkeParameters
#print axioms BHProgressions.BlaschkeParameters.width_pos
#print axioms BHProgressions.BlaschkeParameters.width_le_degree
#print axioms BHProgressions.BlaschkeParameters.degree_factor
#print axioms BHProgressions.BlaschkeParameters.radius_factor
#print axioms BHProgressions.BlaschkeParameters.radius_sq_factor
#print axioms BHProgressions.BlaschkeParameters.sum_dimension_width
#print axioms BHProgressions.BlaschkeParameters.dimension_cast
#print axioms BHProgressions.BlaschkeParameters.n_sq_ge
#print axioms BHProgressions.BlaschkeParameters.degree_ge_width64
#print axioms BHProgressions.BlaschkeParameters.width_lt_dimension
#print axioms BHProgressions.BlaschkeParameters.dimension_ge_two
#print axioms BHProgressions.BlaschkeParameters.radius_pos
#print axioms BHProgressions.BlaschkeParameters.radius_le_width
#print axioms BHProgressions.BlaschkeParameters.mass_loss_bound
#print axioms BHProgressions.BlaschkeParameters.weight_loss_bound
#print axioms BHProgressions.BlaschkeParameters.entropy_exponent_ge_one
#print axioms BHProgressions.BlaschkeParameters.exponent_le_two
#print axioms BHProgressions.BlaschkeParameters.exponent_pos
#print axioms BHProgressions.BlaschkeParameters.lower_gt_one
#print axioms BHProgressions.BlaschkeParameters.arbitrarily_large_degree
