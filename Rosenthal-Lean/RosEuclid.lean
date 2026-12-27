import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset Real
noncomputable section
namespace RosEuclid

def eucl {n : ℕ} (v : Fin n → ℝ) := (∑ k, v k ^ 2) ^ (1/2:ℝ)
def lp {n : ℕ} (p : ℝ) (v : Fin n → ℝ) := (∑ k, |v k| ^ p) ^ (1/p)

/-- Figiel–Lindenstrauss–Milman (2.10), specialized to ℓp with upper
comparison constant one, and the section scaled to lower bound one. -/
def FLM (p c : ℝ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ a : ℝ, 0 < a →
    (∀ v : Fin N → ℝ, a * eucl v ≤ lp p v ∧ lp p v ≤ eucl v) →
    ∃ k : ℕ, c * (N:ℝ) * a^2 ≤ (k:ℝ) ∧
      ∃ T : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ),
        ∀ v, eucl v ≤ lp p (T v) ∧ lp p (T v) ≤ 2 * eucl v

variable {p c : ℝ} {n : ℕ}

lemma eucl_pow (v : Fin n → ℝ) : eucl v ^ p = (∑ k, v k ^ 2)^(p/2) := by
  unfold eucl
  rw [← Real.rpow_mul (sum_nonneg fun _ _ => sq_nonneg _), show 1/2*p = p/2 by ring]

lemma lp_pow (hp : 0 < p) (v : Fin n → ℝ) : lp p v ^ p = ∑ k, |v k|^p := by
  unfold lp
  rw [one_div, Real.rpow_inv_rpow (sum_nonneg fun _ _ =>
    Real.rpow_nonneg (abs_nonneg _) _) hp.ne']

lemma sum_bound (v : Fin n → ℝ) (hp : 2 ≤ p) (s : Finset (Fin n)) :
    (∑ i ∈ s, |v i|^p) ≤ (∑ i ∈ s, v i ^ 2)^(p/2) := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show p/2 ≠ 0 by linarith)]
  | @insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk]
    have he : |v k|^p = (v k ^ 2)^(p/2) := by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
        show 2*(p/2) = p by ring]
    rw [he]
    exact (add_le_add le_rfl ih).trans (Real.add_rpow_le_rpow_add (sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) (by linarith))

lemma comparison (hp : 2 ≤ p) (hn : 0 < n) (v : Fin n → ℝ) :
    (n:ℝ)^(1/p-1/2) * eucl v ≤ lp p v ∧ lp p v ≤ eucl v := by
  have h0 : 0 < p := by linarith
  have h1 : 0 ≤ eucl v := Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _
  have h2 : 0 ≤ lp p v :=
    Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have h3 : 0 < (n:ℝ) := by positivity
  constructor
  · rw [← Real.rpow_le_rpow_iff (by positivity) h2 h0, lp_pow h0, Real.mul_rpow (by positivity) h1,
      eucl_pow, ← Real.rpow_mul h3.le, show (1/p-1/2)*p = -(p/2-1) by field_simp; ring,
      Real.rpow_neg h3.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h3 _)]
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
      (f := fun k => v k ^ 2) (show 1 ≤ p/2 by linarith) (fun _ _ => sq_nonneg _)
    have he (k : Fin n) : (v k ^ 2)^(p/2) = |v k|^p := by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
        show 2*(p/2) = p by ring]
    simpa only [card_univ,Fintype.card_fin,he] using h
  · rw [← Real.rpow_le_rpow_iff h2 h1 h0, lp_pow h0, eucl_pow]
    exact sum_bound v hp univ

def pad {b : ℕ} (t : ℕ) : (Fin b → ℝ) →ₗ[ℝ] (Fin (b+t) → ℝ) where
  toFun v := Fin.append v 0
  map_add' x y := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [Pi.add_apply, Fin.append_left, Fin.append_right]; simp
  map_smul' c x := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [Pi.smul_apply, RingHom.id_apply, Fin.append_left, Fin.append_right]; simp

lemma pad_eucl {b : ℕ} (t : ℕ) (v : Fin b → ℝ) : eucl (pad t v) = eucl v := by
  unfold eucl
  rw [Fin.sum_univ_add]
  simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Fin.append_right]
  simp

lemma dimension (hp : 2 ≤ p) (hc : 0 < c) (hn : 0 < n) {b : ℕ}
    (hn' : ((b:ℝ)/c)^(p/2) ≤ (n:ℝ)) :
    (b:ℝ) ≤ c * (n:ℝ) * ((n:ℝ)^(1/p-1/2))^2 := by
  have hp' : 0 < p := by linarith
  have hn0 : 0 < (n:ℝ) := by positivity
  have h : (b:ℝ)/c ≤ (n:ℝ)^((p/2)⁻¹) :=
    (Real.le_rpow_inv_iff_of_pos (by positivity) hn0.le (by positivity)).mpr hn'
  rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_mul hn0.le, mul_comm (n:ℝ),
    ← Real.rpow_add_one hn0.ne', show (1/p-1/2)*2 + 1 = (p/2)⁻¹ by field_simp; ring]
  rw [mul_comm c]
  exact (div_le_iff₀ hc).mp h

theorem euclidean (hp : 2 < p) (hc : 0 < c) (flm : FLM p c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℕ, 0 < b →
    ∃ L : ℕ, (L:ℝ) ≤ C * (b:ℝ)^(p/2) ∧
    ∃ J : (Fin b → ℝ) →ₗ[ℝ] (Fin L → ℝ), ∀ v,
      (∑ k, v k ^ 2)^(p/2) ≤ ∑ i, |J v i|^p ∧
      (∑ i, |J v i|^p) ≤ C * (∑ k, v k ^ 2)^(p/2) := by
  have hp' : 0 < p := by linarith
  let C := max ((c^(p/2))⁻¹ + 1) ((2:ℝ)^p)
  refine ⟨C, le_trans (by linarith [show 0 < (c^(p/2))⁻¹ by positivity] :
    1 ≤ (c^(p/2))⁻¹ + 1) (le_max_left _ _), ?_⟩
  intro b hb
  let N := ⌈((b:ℝ)/c)^(p/2)⌉₊
  have hn : 0 < N := Nat.lt_ceil.mpr (by simp; positivity)
  obtain ⟨k,hk,T,ht⟩ := flm N hn ((N:ℝ)^(1/p-1/2)) (by positivity) (comparison hp.le hn)
  have hbk : b ≤ k := by
    have h := (dimension hp.le hc hn (Nat.le_ceil (((b:ℝ)/c)^(p/2)))).trans hk
    exact_mod_cast h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hbk
  refine ⟨N, ?_, T.comp (pad t), ?_⟩
  · have hb' := Real.one_le_rpow (by exact_mod_cast hb : 1 ≤ (b:ℝ)) (show 0 ≤ p/2 by positivity)
    calc
      (N:ℝ) ≤ ((b:ℝ)/c)^(p/2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ ((c^(p/2))⁻¹ + 1) * (b:ℝ)^(p/2) := by
        rw [Real.div_rpow (by positivity) hc.le, div_eq_mul_inv]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro v
    obtain ⟨h1,h2⟩ := ht (pad t v)
    rw [pad_eucl] at h1 h2
    have h3 : 0 ≤ eucl v := Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _
    have h4 := Real.rpow_le_rpow h3 h1 hp'.le
    have h5 := Real.rpow_le_rpow (h3.trans h1) h2 hp'.le
    rw [eucl_pow, lp_pow hp'] at h4
    rw [lp_pow hp', Real.mul_rpow (by norm_num) h3, eucl_pow] at h5
    exact ⟨h4, h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _))⟩

#print axioms euclidean
end RosEuclid
