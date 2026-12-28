module
public import APSS_FarMass
public import Mathlib.Algebra.Order.Archimedean.Basic
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 1000000

/-- Bilinear form, with each vector extended by zero off its finite support. -/
@[expose] noncomputable def massBilinear {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑ j, ∑ i, M i j * x j * y i

/-- The column-side tests in the connected mass lemma. -/
@[expose] def columnMassTests {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    (p v R V : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → CutConnected (columnNeighbors B) S →
    ∀ x : Fin n → ℝ, ∀ y : Fin m → ℝ,
      (∀ j ∉ S, x j = 0) →
      (∑ j, |x j|^p ≤ 1) → (∑ i, |y i|^v ≤ 1) →
      (∀ j, |x j|^p ≤ R/(S.card:ℝ)) → (∀ i, |y i|^v ≤ R/(S.card:ℝ)) →
      |massBilinear M x y| ≤ V

/-- Restricted and normalized vector, zero off the indicated support. -/
@[expose] noncomputable def normalizedOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) (a : ℝ) : ι → ℝ :=
  fun i => if i ∈ S then x i/a else 0

theorem normalizedOn_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ∑ j, |normalizedOn S x a j|^p = (∑ j ∈ S, |x j|^p)/a^p := by
  classical
  simp only [normalizedOn]
  have H (j : ι) : |(if j ∈ S then x j/a else 0)|^p =
      if j ∈ S then |x j|^p/a^p else 0 := by
    split_ifs with hj
    · rw [abs_div,abs_of_pos ha,Real.div_rpow (abs_nonneg _) ha.le]
    · simp [Real.zero_rpow hp.ne']
  have hS : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  simp_rw [H,← Finset.sum_filter,hS,Finset.sum_div]

theorem normalizedOn_cap {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) {p a C : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hC : 0 ≤ C) (hx : ∀ j ∈ S, |x j|^p ≤ C*a^p) (j : ι) :
    |normalizedOn S x a j|^p ≤ C := by
  unfold normalizedOn
  split_ifs with hj
  · rw [abs_div,abs_of_pos ha,Real.div_rpow (abs_nonneg _) ha.le]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos ha p)).mpr (hx j hj)
  · simpa [Real.zero_rpow hp.ne'] using hC

theorem massBilinear_normalizedOn {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (S : Finset (Fin n)) (T : Finset (Fin m)) (x : Fin n → ℝ) (y : Fin m → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∑ j ∈ S, ∑ i ∈ T, M i j*x j*y i =
      a*b*massBilinear M (normalizedOn S x a) (normalizedOn T y b) := by
  classical
  unfold massBilinear normalizedOn
  have hS : Finset.univ.filter (fun j => j ∈ S) = S := by ext; simp
  have hT : Finset.univ.filter (fun i => i ∈ T) = T := by ext; simp
  have H (j : Fin n) : (∑ i, M i j * (if j ∈ S then x j/a else 0) *
      (if i ∈ T then y i/b else 0)) =
      if j ∈ S then ∑ i ∈ T, M i j * (x j/a) * (y i/b) else 0 := by
    by_cases hj : j ∈ S
    · simp only [hj,if_true]
      simp_rw [mul_ite,mul_zero,← Finset.sum_filter,hT]
    · simp [hj]
  simp_rw [H,← Finset.sum_filter,hS,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- The actual normalization of a single window. The second mass is taken over
the full near window, so the same statement treats its strictly later subset. -/
theorem normalized_connected_block {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    (S : Finset (Fin n)) (T W : Finset (Fin m)) (hTW : T ⊆ W)
    (x : Fin n → ℝ) (y : Fin m → ℝ) {p v R V c : ℝ}
    (hp : 0 < p) (hv : 0 < v) (hR : 0 < R) (hc : 0 < c)
    (hS : S.Nonempty) (hconn : CutConnected (columnNeighbors B) S)
    (hlo : ∀ j ∈ S, c/R ≤ |x j|^p) (hhi : ∀ j ∈ S, |x j|^p ≤ c)
    (hyhi : ∀ i ∈ T, |y i|^v ≤ c) (hTests : columnMassTests B M p v R V) :
    let a := (∑ j ∈ S, |x j|^p)^(1/p)
    let d := (∑ i ∈ W, |y i|^v)^(1/v)
    |∑ j ∈ S, ∑ i ∈ T, M i j*x j*y i| ≤ a * max d (a^(p/v)) * V := by
  intro a d
  let b := max d (a^(p/v))
  let h : ℝ := S.card
  have hh : 0 < h := by dsimp [h]; exact_mod_cast Finset.card_pos.mpr hS
  have hmass : h*(c/R) ≤ ∑ j ∈ S, |x j|^p := by
    simpa only [Finset.sum_const,nsmul_eq_mul,h] using Finset.sum_le_sum hlo
  have ha : 0 < a := Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) hmass) _
  have hb : 0 < b := (Real.rpow_pos_of_pos ha _).trans_le (le_max_right _ _)
  have haP : a^p = ∑ j ∈ S, |x j|^p := by
    dsimp [a]; rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hp.ne',Real.rpow_one]
  have hdV : d^v = ∑ i ∈ W, |y i|^v := by
    dsimp [d]; rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hv.ne',Real.rpow_one]
  have hab : a^p ≤ b^v := by
    have H := Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) (le_max_right d (a^(p/v))) hv.le
    rwa [← Real.rpow_mul ha.le,div_mul_cancel₀ p hv.ne'] at H
  have hdb : d^v ≤ b^v := Real.rpow_le_rpow (by dsimp [d]; positivity) (le_max_left _ _) hv.le
  have hcA : c ≤ (R/h)*a^p := by
    rw [← haP] at hmass
    have H : h*c ≤ R*a^p := by
      have he : h*(c/R) = (h*c)/R := by ring
      rw [he] at hmass
      exact (div_le_iff₀ hR).mp hmass |>.trans_eq (mul_comm _ _)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hh).mpr (by simpa only [mul_comm c h] using H)
  have ha0 : ∑ j, |normalizedOn S x a j|^p ≤ 1 := by
    rw [normalizedOn_power S x hp ha,← haP,div_self (Real.rpow_pos_of_pos ha p).ne']
  have hb0 : ∑ i, |normalizedOn T y b i|^v ≤ 1 := by
    rw [normalizedOn_power T y hv hb]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hb v)).mpr
    rw [one_mul]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hTW
      (fun i _ _ => Real.rpow_nonneg (abs_nonneg _) _)).trans (hdV ▸ hdb)
  have hxa := normalizedOn_cap S x hp ha (show 0 ≤ R/h by positivity)
    (fun j hj => (hhi j hj).trans hcA)
  have hyb := normalizedOn_cap T y hv hb (show 0 ≤ R/h by positivity)
    (fun i hi => (hyhi i hi).trans (hcA.trans (mul_le_mul_of_nonneg_left hab (by positivity))))
  have ht := hTests S hS hconn _ _ (fun j hj => by simp [normalizedOn,hj]) ha0 hb0 hxa hyb
  rw [massBilinear_normalizedOn M S T x y ha hb,abs_mul,abs_of_nonneg (mul_nonneg ha.le hb.le)]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg ha.le hb.le)

#print axioms normalizedOn_power
#print axioms normalizedOn_cap
#print axioms massBilinear_normalizedOn
#print axioms normalized_connected_block
end APSS
