import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace RosLogGap

/-- The squared weights, indexed from zero. -/
noncomputable def weights (p : ℝ) (n i : ℕ) : ℝ :=
  (min 1 ((n : ℝ) ^ (1/p) * ((i : ℝ)+1) ^ (-(p-1)/p))) ^ (1/2 : ℝ)

noncomputable def mass (p : ℝ) (n i : ℕ) : ℝ :=
  min 1 ((n : ℝ) ^ (1/(p-1)) / ((i : ℝ)+1))

theorem mass_nonneg (p : ℝ) (n i : ℕ) : 0 ≤ mass p n i := by
  unfold mass
  exact le_min (by norm_num) (by positivity)

theorem weight_nonneg (p : ℝ) (n i : ℕ) : 0 ≤ weights p n i := by
  unfold weights
  exact Real.rpow_nonneg (le_min (by norm_num) (by positivity)) _

theorem weight_square (p : ℝ) (n i : ℕ) :
    (weights p n i)^2 =
      min 1 ((n : ℝ)^(1/p)*((i : ℝ)+1)^(-(p-1)/p)) := by
  unfold weights
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_min (by norm_num) (by positivity))]
  norm_num

theorem weight_le_one (p : ℝ) (n i : ℕ) : weights p n i ≤ 1 := by
  unfold weights
  conv_rhs => rw [← Real.one_rpow (1/2 : ℝ)]
  exact Real.rpow_le_rpow (le_min (by norm_num) (by positivity)) (min_le_left ..) (by norm_num)

theorem weight_antitone {p : ℝ} (hp : 2 < p) (n : ℕ) : Antitone (weights p n) := by
  intro i j hij
  unfold weights
  apply Real.rpow_le_rpow (le_min (by norm_num) (by positivity)) _ (by norm_num)
  apply min_le_min_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem weights_mass {p : ℝ} (hp : 2 < p) (n i : ℕ) :
    weights p n i ^ (2*p/(p-1)) = mass p n i := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p-1 ≠ 0 := by linarith
  have hq : 0 ≤ p/(p-1) := div_nonneg (by linarith) (by linarith)
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hi : 0 ≤ (i : ℝ)+1 := by positivity
  have hx : 0 ≤ (n : ℝ) ^ (1/p) * ((i : ℝ)+1) ^ (-(p-1)/p) := by positivity
  unfold weights mass
  rw [← Real.rpow_mul (le_min zero_le_one hx)]
  have he : (1/2 : ℝ)*(2*p/(p-1)) = p/(p-1) := by ring
  rw [he]
  rcases le_total 1 ((n : ℝ) ^ (1/p) * ((i : ℝ)+1) ^ (-(p-1)/p)) with h|h
  · rw [min_eq_left h, Real.one_rpow, min_eq_left]
    have hh := Real.rpow_le_rpow zero_le_one h hq
    rwa [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn,
      ← Real.rpow_mul hi, show 1/p*(p/(p-1))=1/(p-1) by field_simp,
      show -(p-1)/p*(p/(p-1))= -1 by field_simp, Real.rpow_neg_one, ← div_eq_mul_inv] at hh
  · rw [min_eq_right h, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn,
      ← Real.rpow_mul hi, show 1/p*(p/(p-1))=1/(p-1) by field_simp,
      show -(p-1)/p*(p/(p-1))= -1 by field_simp, Real.rpow_neg_one, ← div_eq_mul_inv]
    rw [min_eq_right]
    have hh := Real.rpow_le_rpow hx h hq
    rwa [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn,
      ← Real.rpow_mul hi, show 1/p*(p/(p-1))=1/(p-1) by field_simp,
      show -(p-1)/p*(p/(p-1))= -1 by field_simp, Real.rpow_neg_one, ← div_eq_mul_inv] at hh

theorem symmetric_prefix {p : ℝ} (hp : 2 < p) (n i : ℕ) :
    weights p n i ^ (2*p) * ((i : ℝ)+1) ^ (p-1) ≤ n := by
  have h : weights p n i ^ (2*p/(p-1)) ≤ (n : ℝ) ^ (1/(p-1)) / ((i : ℝ)+1) := by
    rw [weights_mass hp]
    exact min_le_right .. 
  have hmul : weights p n i ^ (2*p/(p-1)) * ((i : ℝ)+1) ≤ (n : ℝ) ^ (1/(p-1)) :=
    (le_div_iff₀ (by positivity)).mp h
  have hww : 0 ≤ weights p n i := weight_nonneg ..
  have hp1 : p-1 ≠ 0 := by linarith
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ weights p n i ^ (2*p/(p-1))*((i : ℝ)+1)) hmul (by linarith : 0 ≤ p-1)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (weight_nonneg ..),
    ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)),
    show 2*p/(p-1)*(p-1)=2*p by field_simp,
    show 1/(p-1)*(p-1)=1 by field_simp, Real.rpow_one] at hh
  exact hh

/-- An elementary telescoping estimate for the harmonic upper bound. -/
theorem harmonic_upper (n : ℕ) :
    (∑ i ∈ range n, (1 : ℝ)/((i : ℝ)+1)) ≤ 1 + log (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/((n : ℝ)+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have h' : (1:ℝ)/((n : ℝ)+1) ≤ log ((n : ℝ)+1) - log (n : ℝ) := by
      have he : (n : ℝ)/((n : ℝ)+1)-1 = -1/((n : ℝ)+1) := by field_simp <;> ring
      rw [he] at h
      have he2 : (-1 : ℝ)/((n : ℝ)+1) = -(1/((n : ℝ)+1)) := by ring
      rw [he2] at h
      linarith
    rw [sum_range_succ, Nat.cast_succ]
    linarith

theorem mass_tail_lower (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (n : ℝ) ^ (1/(p-1)) * (log ((n : ℝ) + 1 + (n : ℝ) ^ (1/(p-1))) -
      log ((k : ℝ) + 1 + (n : ℝ) ^ (1/(p-1)))) ≤ ∑ i ∈ Ico k n, mass p n i := by
  let A : ℝ := (n : ℝ) ^ (1/(p-1))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  change A * (log ((n : ℝ)+1+A)-log ((k : ℝ)+1+A)) ≤ _
  have htel (m : ℕ) : (∑ i ∈ range m,
    (log ((i : ℝ)+2+A)-log ((i : ℝ)+1+A))) = log ((m : ℝ)+1+A)-log (1+A) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      have h : ((m : ℝ)+1)+1+A = (m : ℝ)+2+A := by ring
      rw [h]
      ring
  have htel2 : (∑ i ∈ Ico k n, (log ((i : ℝ)+2+A)-log ((i : ℝ)+1+A))) =
      log ((n : ℝ)+1+A)-log ((k : ℝ)+1+A) := by
    rw [sum_Ico_eq_sub _ hk, htel, htel]
    ring
  rw [← htel2, mul_sum]
  apply sum_le_sum
  intro i hi
  have h1 : 0 < (i : ℝ)+1+A := by positivity
  have h2 : 0 < (i : ℝ)+2+A := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < ((i : ℝ)+2+A)/((i : ℝ)+1+A) by positivity)
  rw [Real.log_div h2.ne' h1.ne'] at h
  have he : ((i : ℝ)+2+A)/((i : ℝ)+1+A)-1 = 1/((i : ℝ)+1+A) := by field_simp <;> ring
  rw [he] at h
  apply (mul_le_mul_of_nonneg_left h hA).trans
  unfold mass
  change A*(1/((i : ℝ)+1+A)) ≤ min 1 (A/((i : ℝ)+1))
  rw [mul_one_div]
  apply le_min
  · exact (div_le_one h1).mpr (by linarith)
  · exact div_le_div_of_nonneg_left hA (by positivity) (by linarith)

theorem mass_sum_upper (p : ℝ) (n : ℕ) :
    (∑ i ∈ range n, mass p n i) ≤ (n : ℝ) ^ (1/(p-1)) * (1 + log n) := by
  calc
    _ ≤ ∑ i ∈ range n, (n : ℝ) ^ (1/(p-1)) * (1/((i : ℝ)+1)) := by
      apply sum_le_sum
      intro i hi
      rw [mul_one_div]
      exact min_le_right .. 
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (harmonic_upper n) (by positivity)


noncomputable def target (p : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (1 + log n) ^ (p-1)

theorem target_log (p : ℝ) (n : ℕ) (hn : 0 < n) :
    target p n = (n : ℝ)*(log (Real.exp 1*n))^(p-1) := by
  unfold target
  rw [Real.log_mul (by positivity) (by exact_mod_cast hn.ne'), Real.log_exp]

noncomputable def cutoffCost (p : ℝ) (n k : ℕ) : ℝ :=
  (n : ℝ) + (k : ℝ)^(p/2)/(2 : ℝ)^p +
    (∑ i ∈ Ico k n, mass p n i)^(p-1)/(2 : ℝ)^(2*p)

theorem upper_cost {p : ℝ} (hp : 2 < p) (n : ℕ) (hn : 0 < n) :
    cutoffCost p n 0 ≤ 2 * target p n := by
  have hp1 : p-1 ≠ 0 := by linarith
  have h0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ 1 + log (n : ℝ) := by linarith [Real.log_nonneg h1]
  have hL0 : 0 ≤ 1 + log (n : ℝ) := by linarith
  have hm : 0 ≤ ∑ i ∈ range n, mass p n i := sum_nonneg fun i _ => mass_nonneg ..
  have hh := Real.rpow_le_rpow hm (mass_sum_upper p n) (show 0 ≤ p-1 by linarith)
  rw [Real.mul_rpow (by positivity) hL0, ← Real.rpow_mul h0.le,
    show 1/(p-1)*(p-1)=1 by field_simp, Real.rpow_one] at hh
  have hen : (n : ℝ) ≤ target p n := by
    unfold target
    simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hL (show 0 ≤ p-1 by linarith)) h0.le
  have hD : 1 ≤ (2:ℝ)^(2*p) := Real.one_le_rpow (by norm_num) (by linarith)
  have hdiv : (∑ i ∈ range n, mass p n i)^(p-1)/(2:ℝ)^(2*p) ≤ target p n := by
    apply (div_le_self (Real.rpow_nonneg hm _) hD).trans
    exact hh
  unfold cutoffCost
  rw [Nat.cast_zero, Real.zero_rpow (by linarith : p/2 ≠ 0), zero_div, add_zero, Nat.Ico_zero_eq_range]
  linarith

/-- Uniform lower bound for every admissible cutoff, by elementary logarithmic
telescoping and the competition between the head and tail terms. -/
theorem lower_cost {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n →
      target p n ≤ C * cutoffCost p n k := by
  let a : ℝ := max (1/2+1/p) (1/(p-1))
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hpa : 1/2+1/p ≤ a := le_max_left ..
  have hpb : 1/(p-1) ≤ a := le_max_right ..
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hpa
  have ha1 : a < 1 := by
    apply max_lt
    · have hh : 1/p < (1:ℝ)/2 := by
        exact (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hp0 (by norm_num : (0:ℝ)<2)).2 hp
      linarith
    · exact (div_lt_one hp1).2 (by linarith)
  have haq : 1 < a*(p/2) := by
    have hh := mul_le_mul_of_nonneg_right hpa (show 0 ≤ p/2 by positivity)
    have he : (1/2+1/p)*(p/2)=p/4+1/2 := by field_simp <;> ring
    rw [he] at hh
    linarith
  let b : ℝ := (a*(p/2)-1)/(p-1)
  have hb : 0 < b := div_pos (by linarith) hp1
  let δ : ℝ := (1-a)/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd1 : δ ≤ 1 := by dsimp [δ]; linarith
  let M : ℝ := 1+2*(log 3+1)/(1-a)
  have hlog3 : 0 ≤ log 3 := Real.log_nonneg (by norm_num)
  have hM : 0 < M := by
    unfold M
    have ha : 0 < 1-a := by linarith
    positivity
  let C₀ : ℝ := M^(p-1)
  let C₁ : ℝ := (1+1/b)^(p-1)*(2:ℝ)^p
  let C₂ : ℝ := (2:ℝ)^(2*p)/δ^(p-1)
  have hC₀ : 0 < C₀ := Real.rpow_pos_of_pos hM _
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  let C : ℝ := max C₀ (max C₁ C₂)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left ..)
  refine ⟨C,hC,?_⟩
  intro n hn k hkn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let L := 1+log (n : ℝ)
  have hL : 1 ≤ L := by unfold L; linarith [Real.log_nonneg hn1]
  have hL0 : 0 ≤ L := by linarith
  let T : ℝ := ∑ i ∈ Ico k n, mass p n i
  have hT : 0 ≤ T := sum_nonneg fun i _ => mass_nonneg ..
  have H0 : (n : ℝ) ≤ cutoffCost p n k := by
    unfold cutoffCost
    change (n : ℝ) ≤ _ + _ + T^(p-1)/(2:ℝ)^(2*p)
    have hh : 0 ≤ (k : ℝ)^(p/2)/(2:ℝ)^p := by positivity
    have ht : 0 ≤ T^(p-1)/(2:ℝ)^(2*p) := by positivity
    linarith
  have H1 : (k : ℝ)^(p/2)/(2:ℝ)^p ≤ cutoffCost p n k := by
    unfold cutoffCost
    change _ ≤ _ + _ + T^(p-1)/(2:ℝ)^(2*p)
    have hh : 0 ≤ T^(p-1)/(2:ℝ)^(2*p) := by positivity
    linarith
  have H2 : T^(p-1)/(2:ℝ)^(2*p) ≤ cutoffCost p n k := by
    unfold cutoffCost
    change _ ≤ _ + _ + T^(p-1)/(2:ℝ)^(2*p)
    have hh : 0 ≤ (k : ℝ)^(p/2)/(2:ℝ)^p := by positivity
    linarith
  have H : 0 ≤ cutoffCost p n k := hn0.le.trans H0
  change (n : ℝ)*L^(p-1) ≤ _
  by_cases hsmall : L ≤ M
  · have he := Real.rpow_le_rpow hL0 hsmall hp1.le
    calc
      _ ≤ (n : ℝ)*C₀ := mul_le_mul_of_nonneg_left he hn0.le
      _ = C₀*(n : ℝ) := mul_comm ..
      _ ≤ C₀*cutoffCost p n k := mul_le_mul_of_nonneg_left H0 hC₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) H
  by_cases hlarge : (n : ℝ)^a ≤ k
  · have hnB : 1 ≤ (n : ℝ)^b := Real.one_le_rpow hn1 hb.le
    have hlog := Real.log_le_rpow_div hn0.le hb
    have hLb : L ≤ (1+1/b)*(n : ℝ)^b := by
      have he : (1+1/b)*(n : ℝ)^b = (n : ℝ)^b + (n : ℝ)^b/b := by ring
      rw [he]
      unfold L
      linarith
    have he := Real.rpow_le_rpow hL0 hLb hp1.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le,
      show b*(p-1)=a*(p/2)-1 by dsimp [b]; field_simp <;> ring] at he
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hlarge (show 0 ≤ p/2 by positivity)
    rw [← Real.rpow_mul hn0.le] at hh
    calc
      _ ≤ (n : ℝ)*((1+1/b)^(p-1)*(n : ℝ)^(a*(p/2)-1)) := mul_le_mul_of_nonneg_left he hn0.le
      _ = (1+1/b)^(p-1)*(n : ℝ)^(a*(p/2)) := by
        have hpow : (n : ℝ)*(n : ℝ)^(a*(p/2)-1) = (n : ℝ)^(a*(p/2)) := by
          calc
            _ = (n : ℝ)^(1:ℝ)*(n : ℝ)^(a*(p/2)-1) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
        calc
          _ = (1+1/b)^(p-1)*((n : ℝ)*(n : ℝ)^(a*(p/2)-1)) := by ring
          _ = _ := by rw [hpow]
      _ ≤ (1+1/b)^(p-1)*(k : ℝ)^(p/2) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = C₁*((k : ℝ)^(p/2)/(2:ℝ)^p) := by unfold C₁; field_simp <;> ring
      _ ≤ C₁*cutoffCost p n k := mul_le_mul_of_nonneg_left H1 hC₁.le
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) H
  · have haN : 1 ≤ (n : ℝ)^a := Real.one_le_rpow hn1 ha0.le
    have hNA : (n : ℝ)^(1/(p-1)) ≤ (n : ℝ)^a := Real.rpow_le_rpow_of_exponent_le hn1 hpb
    have hden : (k : ℝ)+1+(n : ℝ)^(1/(p-1)) ≤ 3*(n : ℝ)^a := by
      linarith [le_of_lt (not_le.mp hlarge)]
    have hlogden := Real.log_le_log (show 0 < (k : ℝ)+1+(n : ℝ)^(1/(p-1)) by positivity) hden
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn0] at hlogden
    have hnum : (n : ℝ) ≤ (n : ℝ)+1+(n : ℝ)^(1/(p-1)) := by
      have hx : 0 ≤ (n : ℝ)^(1/(p-1)) := by positivity
      linarith
    have hlognum := Real.log_le_log hn0 hnum
    have hMlarge : M < L := lt_of_not_ge hsmall
    have hLlarge : log 3+1 < δ * log (n : ℝ) := by
      unfold M L at hMlarge
      unfold δ
      have h := (div_lt_iff₀ (show 0 < 1-a by linarith)).mp (show 2*(log 3+1)/(1-a) < log (n : ℝ) by linarith)
      nlinarith
    have hlogdiff : δ*L ≤ log ((n : ℝ)+1+(n : ℝ)^(1/(p-1))) -
        log ((k : ℝ)+1+(n : ℝ)^(1/(p-1))) := by
      unfold L
      have he : (1-a) = 2*δ := by unfold δ; ring
      nlinarith
    have hTail := (mul_le_mul_of_nonneg_left hlogdiff (Real.rpow_nonneg hn0.le _)).trans (mass_tail_lower p n k hkn)
    change (n : ℝ)^(1/(p-1))*(δ*L) ≤ T at hTail
    have he := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ)^(1/(p-1))*(δ*L)) hTail hp1.le
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hd.le hL0,
      ← Real.rpow_mul hn0.le, show 1/(p-1)*(p-1)=1 by field_simp, Real.rpow_one] at he
    have he' : (n : ℝ)*L^(p-1) ≤ T^(p-1)/δ^(p-1) := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hd _)).2
      calc
        _ = (n : ℝ)*(δ^(p-1)*L^(p-1)) := by ring
        _ ≤ _ := he
    calc
      _ ≤ _ := he'
      _ = C₂*(T^(p-1)/(2:ℝ)^(2*p)) := by unfold C₂; field_simp <;> ring
      _ ≤ C₂*cutoffCost p n k := mul_le_mul_of_nonneg_left H2 hC₂.le
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) H

#print axioms weight_square
#print axioms target_log
#print axioms weights_mass
#print axioms symmetric_prefix
#print axioms lower_cost
#print axioms upper_cost

end RosLogGap
