/- Section 7 of Qudit BH: weighted endpoint, incidence estimates and
   exponential constants. All sums are over arbitrary finite types. -/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace QuditWeightedFinal
noncomputable section
open Classical
variable {ν J : Type*} [Fintype ν] [Fintype J]

def siteEnergy (supp : J → Finset ν) (b : J → ℝ) (i : ν) : ℝ :=
    ∑ S, if i ∈ supp S then b S ^ 2 else 0

def pairEnergy (supp : J → Finset ν) (b : J → ℝ) (i v : ν) : ℝ :=
    ∑ S, if i ∈ supp S ∧ v ∈ supp S then b S ^ 2 else 0

theorem siteEnergy_nonneg (supp : J → Finset ν) (b : J → ℝ) (i : ν) :
    0 ≤ siteEnergy supp b i := by
  unfold siteEnergy
  apply Finset.sum_nonneg
  intro S hS
  split <;> positivity

theorem pairEnergy_nonneg (supp : J → Finset ν) (b : J → ℝ) (i v : ν) :
    0 ≤ pairEnergy supp b i v := by
  unfold pairEnergy
  apply Finset.sum_nonneg
  intro S hS
  split <;> positivity

theorem pairEnergy_symm (supp : J → Finset ν) (b : J → ℝ) (i v : ν) :
    pairEnergy supp b i v = pairEnergy supp b v i := by simp [pairEnergy,and_comm]

/-- Every supported coefficient is counted r times, even when some
    padded coefficients are zero and have invalid support. -/
theorem incidence (supp : J → Finset ν) (b : J → ℝ) (r : ℕ)
    (hcard : ∀ S, b S ≠ 0 → (supp S).card = r) (v : ν) :
    (∑ i, pairEnergy supp b i v) = (r : ℝ) * siteEnergy supp b v := by
  unfold pairEnergy siteEnergy
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hb : b S = 0
  · simp [hb]
  by_cases hv : v ∈ supp S
  · simp only [hv,and_true,if_true]
    rw [← Finset.sum_filter]
    simp [hcard S hb]
  · simp [hv]

theorem incidence_right (supp : J → Finset ν) (b : J → ℝ) (r : ℕ)
    (hcard : ∀ S, b S ≠ 0 → (supp S).card = r) (i : ν) :
    (∑ v, pairEnergy supp b i v) = (r : ℝ) * siteEnergy supp b i := by
  simp_rw [pairEnergy_symm supp b i]
  exact incidence supp b r hcard i

def admissible (supp : J → Finset ν) (b : J → ℝ) : Prop :=
    (∀ S, 0 ≤ b S) ∧ (∀ v, siteEnergy supp b v ≤ 1)

theorem incidence_le_r (supp : J → Finset ν) (b : J → ℝ) (r : ℕ)
    (hcard : ∀ S, b S ≠ 0 → (supp S).card = r) (hb : admissible supp b) (v : ν) :
    (∑ i, pairEnergy supp b i v) ≤ r := by
  rw [incidence supp b r hcard v]
  simpa using mul_le_mul_of_nonneg_left (hb.2 v) (Nat.cast_nonneg r)

def supportSum (supp : J → Finset ν) (lam : ν → ℝ) (S : J) : ℝ :=
    ∑ v ∈ supp S, lam v

/-- Exchange between coefficient and site sums, used in W(a). -/
theorem weighted_exchange (supp : J → Finset ν) (lam : ν → ℝ) (b c : J → ℝ) :
    ∑ S, (supportSum supp lam S * b S) * c S =
      ∑ v, lam v * ∑ S, if v ∈ supp S then b S*c S else 0 := by
  unfold supportSum
  simp_rw [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.sum_mul]
  rw [show supp S = Finset.univ.filter (fun v => v ∈ supp S) by ext v; simp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hm : v ∈ supp S <;> simp [hm]

/-- Cauchy--Schwarz for the two incidence-restricted arrays. -/
theorem restricted_pairing_le_one (supp : J → Finset ν) (b c : J → ℝ)
    (hb : admissible supp b) (hc : admissible supp c) (v : ν) :
    (∑ S, if v ∈ supp S then b S*c S else 0) ≤ 1 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ.filter (fun S => v ∈ supp S)) b c
  simp_rw [Finset.sum_filter] at h
  have hb' : Real.sqrt (siteEnergy supp b v) ≤ 1 := Real.sqrt_le_one.mpr (hb.2 v)
  have hc' : Real.sqrt (siteEnergy supp c v) ≤ 1 := Real.sqrt_le_one.mpr (hc.2 v)
  exact h.trans (by
    change Real.sqrt (siteEnergy supp b v) * Real.sqrt (siteEnergy supp c v) ≤ 1
    simpa using mul_le_mul hb' hc' (Real.sqrt_nonneg _) zero_le_one)

/-- Complementary slackness is exactly the weighted saturation identity. -/
theorem saturation (supp : J → Finset ν) (b : J → ℝ) (lam : ν → ℝ)
    (hlam : ∀ i, 0 ≤ lam i)
    (hsat : ∀ i, 0 < lam i → siteEnergy supp b i = 1) :
    (∑ i, lam i * siteEnergy supp b i) = ∑ i, lam i := by
  apply Finset.sum_congr rfl
  intro i hi
  rcases (hlam i).eq_or_lt with h | h
  · simp [← h]
  · rw [hsat i h, mul_one]

/-- A feasible optimal pair (b, λ) certifies both the universal upper
    bound on W(a) and attainment, without requiring a numerical optimizer. -/
theorem dual_optimum (supp : J → Finset ν) (a b : J → ℝ) (lam : ν → ℝ)
    (hb : admissible supp b) (hlam : ∀ i, 0 ≤ lam i)
    (hrel : ∀ S, a S = supportSum supp lam S * b S)
    (hsat : ∀ i, 0 < lam i → siteEnergy supp b i = 1) :
    (∀ c, admissible supp c → (∑ S, a S*c S) ≤ ∑ i, lam i) ∧
    (∑ S, a S*b S) = ∑ i, lam i := by
  constructor
  · intro c hc
    simp_rw [hrel, weighted_exchange]
    apply Finset.sum_le_sum
    intro i hi
    simpa using mul_le_mul_of_nonneg_left (restricted_pairing_le_one supp b c hb hc i) (hlam i)
  · simp_rw [hrel, weighted_exchange]
    simp only [← pow_two]
    change (∑ i, lam i * siteEnergy supp b i) = _
    exact saturation supp b lam hlam hsat

/-- Summation of the commutator estimate from Lemma 6.2. -/
theorem commutator_square_bound (supp : J → Finset ν) (b : J → ℝ) (r : ℕ)
    (hcard : ∀ S, b S ≠ 0 → (supp S).card = r) (hb : admissible supp b)
    (c : ν → ν → ℝ)
    (hc : ∀ i j, c i j ≤ 2 * (3 : ℝ)^r * ∑ v, pairEnergy supp b i v * pairEnergy supp b j v)
    (i : ν) :
    (∑ j, c i j) ≤ 2 * (r : ℝ)^2 * (3 : ℝ)^r * siteEnergy supp b i := by
  calc
    _ ≤ ∑ j, 2 * (3 : ℝ)^r * ∑ v, pairEnergy supp b i v * pairEnergy supp b j v :=
      Finset.sum_le_sum fun j hj => hc i j
    _ = 2 * (3 : ℝ)^r * ∑ v, pairEnergy supp b i v * (∑ j, pairEnergy supp b j v) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ 2 * (3 : ℝ)^r * ∑ v, pairEnergy supp b i v * r := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
        (incidence_le_r supp b r hcard hb v) (pairEnergy_nonneg supp b i v)
    _ = _ := by
      rw [← Finset.sum_mul, incidence_right supp b r hcard i]
      ring

def L (r : ℕ) : ℝ := (1 + Real.sqrt 2 * r) * Real.sqrt ((3 : ℝ)^r)

theorem L_pos (r : ℕ) : 0 < L r := by unfold L; positivity

/-- Condition of Lemma 5.2 with L=(1+√2 r)3^{r/2}. -/
theorem criterion (supp : J → Finset ν) (b : J → ℝ) (r : ℕ)
    (hcard : ∀ S, b S ≠ 0 → (supp S).card = r) (hb : admissible supp b)
    (q : ν → ℝ) (c : ν → ν → ℝ)
    (hq : ∀ i, q i ^ 2 ≤ (3 : ℝ)^r * siteEnergy supp b i ^ 2)
    (hc : ∀ i j, c i j ≤ 2 * (3 : ℝ)^r * ∑ v, pairEnergy supp b i v * pairEnergy supp b j v)
    (i : ν) :
    q i + Real.sqrt (∑ j, c i j) ≤ L r * Real.sqrt (siteEnergy supp b i) := by
  have he := siteEnergy_nonneg supp b i
  have he' : siteEnergy supp b i ≤ Real.sqrt (siteEnergy supp b i) := by
    apply Real.le_sqrt_of_sq_le
    calc
      siteEnergy supp b i ^ 2 ≤ siteEnergy supp b i * 1 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hb.2 i) he
      _ = _ := mul_one _
  have hq' : q i ≤ Real.sqrt ((3 : ℝ)^r) * Real.sqrt (siteEnergy supp b i) := by
    calc
      _ ≤ Real.sqrt ((3 : ℝ)^r * siteEnergy supp b i ^ 2) := Real.le_sqrt_of_sq_le (hq i)
      _ = Real.sqrt ((3 : ℝ)^r) * siteEnergy supp b i := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_nonneg he]
      _ ≤ _ := mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg _)
  have hc' : Real.sqrt (∑ j, c i j) ≤ Real.sqrt 2 * r * Real.sqrt ((3 : ℝ)^r) *
      Real.sqrt (siteEnergy supp b i) := by
    calc
      _ ≤ Real.sqrt (2 * (r : ℝ)^2 * (3 : ℝ)^r * siteEnergy supp b i) :=
        Real.sqrt_le_sqrt (commutator_square_bound supp b r hcard hb c hc i)
      _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg r)]
  unfold L
  calc
    _ ≤ _ := add_le_add hq' hc'
    _ = _ := by ring


section Scaling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normalizeComponent (x : E) (l : ℝ) : E :=
    if ‖x‖ = 0 then 0 else l⁻¹ • x

theorem normalized_component (x : E) (l b : ℝ) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hrel : ‖x‖ = l*b) (hzero : ‖x‖ = 0 → b = 0) :
    ‖normalizeComponent x l‖ = b ∧ l • normalizeComponent x l = x := by
  by_cases hz : ‖x‖ = 0
  · have hx := norm_eq_zero.mp hz
    simp [normalizeComponent,hz,hzero hz,hx]
  · have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm (by
      intro he
      apply hz
      simp [hrel,he]))
    rw [normalizeComponent, if_neg hz]
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hl), hrel, ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hl'), one_mul]
    · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hl'), one_smul]
end Scaling

theorem nat_le_two_pow (r : ℕ) : (r : ℝ) ≤ (2 : ℝ)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Nat.cast_succ, pow_succ]
    have h : (1 : ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    linarith

theorem L_bound (r : ℕ) (hr : 1 ≤ r) : L r ≤ 3 * (r : ℝ) * (2 : ℝ)^r := by
  have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hs3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hs3r : ∀ n : ℕ, Real.sqrt ((3 : ℝ)^n) ≤ (2 : ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), pow_succ]
      exact mul_le_mul ih hs3 (Real.sqrt_nonneg _) (by positivity)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold L
  calc
    _ ≤ (1 + 2 * (r : ℝ)) * (2 : ℝ)^r :=
      mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_right hs2 (Nat.cast_nonneg r)) _) (hs3r r)
        (Real.sqrt_nonneg _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- All numerical losses, including one reduction factor R^r and one
    factor 2 for Hermitian/anti-Hermitian decomposition, are exponential.
    Taking R=2e gives the explicit absolute constant C=768e. -/
theorem exponential_constant (r : ℕ) (hr : 1 ≤ r) (R : ℝ) (hR : 0 ≤ R) :
    2 * (4 * L r * r * (2 : ℝ)^r) * R^r ≤ (384 * R)^r := by
  have hrpow := nat_le_two_pow r
  have hl := L_bound r hr
  have h24 : (24 : ℝ) ≤ 24^r := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 24 by norm_num) hr
    simpa using h
  calc
    _ ≤ 2 * (4 * (3 * (r : ℝ) * (2 : ℝ)^r) * r * (2 : ℝ)^r) * R^r := by
      gcongr
    _ = 24 * ((r : ℝ)^2 * (4 : ℝ)^r * R^r) := by
      rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow]
      ring
    _ ≤ 24 * (((2 : ℝ)^r)^2 * (4 : ℝ)^r * R^r) := by gcongr
    _ = 24 * (16 * R)^r := by
      rw [← pow_mul, mul_comm r 2, pow_mul]
      rw [show (2 : ℝ)^2 = 4 by norm_num, ← mul_pow, ← mul_pow]
      norm_num
    _ ≤ (24 : ℝ)^r * (16 * R)^r := mul_le_mul_of_nonneg_right h24 (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- The final inequality once the signed-sum criterion and both operator
    norm estimates (Lemmas 5.2 and 6.1) are instantiated. -/
theorem final_bound (r : ℕ) (hr : 1 ≤ r) (R M W Wblock T S : ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hweighted : Wblock ≤ 4 * L r * S)
    (hsigned : S ≤ r*T) (hcompare : T ≤ (2 : ℝ)^r*M)
    (hreduction : W ≤ 2 * R^r * Wblock) :
    W ≤ (384*R)^r * M := by
  have hblock : Wblock ≤ (4 * L r * r * (2 : ℝ)^r) * M := by
    calc
      _ ≤ _ := hweighted
      _ ≤ 4 * L r * (r*T) := mul_le_mul_of_nonneg_left hsigned (by unfold L; positivity)
      _ ≤ 4 * L r * (r*((2 : ℝ)^r*M)) := by
        gcongr
        exact mul_nonneg (by norm_num) (L_pos r).le
      _ = _ := by ring
  calc
    _ ≤ _ := hreduction
    _ ≤ 2 * R^r * ((4 * L r * r * (2 : ℝ)^r)*M) := mul_le_mul_of_nonneg_left hblock (by positivity)
    _ = (2 * (4 * L r * r * (2 : ℝ)^r) * R^r)*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exponential_constant r hr R hR) hM

#print axioms incidence
#print axioms dual_optimum
#print axioms normalized_component
#print axioms commutator_square_bound
#print axioms criterion
#print axioms exponential_constant
#print axioms final_bound
end
end QuditWeightedFinal
