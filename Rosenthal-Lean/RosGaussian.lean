import RosJS
open Finset Real RosEuclid RosMiddle
namespace RosGaussian

/-- Numerical specialization of the two external Gaussian estimates, with
unit Lipschitz constant and epsilon = 1. This is a hypothesis, not an import. -/
def GaussianInput (p : ℝ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ a : ℝ, 0 < a →
    (∀ v : Fin N → ℝ, a * eucl v ≤ RosEuclid.lp p v ∧ RosEuclid.lp p v ≤ eucl v) →
    ∃ M : ℝ, a * ((N:ℝ) / √((N:ℝ)+2)) ≤ M ∧
    ∀ k : ℕ, 0 < k → (225/16:ℝ)*k*(2+1)^2 ≤ M^2 →
    ∃ T : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ),
      ∀ v, eucl v ≤ RosEuclid.lp p (T v) ∧ RosEuclid.lp p (T v) ≤ 2 * eucl v

lemma critical {N a M k : ℝ} (hn : 1 ≤ N) (ha : 0 < a)
    (hm : a * (N / √(N+2)) ≤ M) (hk : k ≤ 1/384*N*a^2) :
    (225/16:ℝ)*k*(2+1)^2 ≤ M^2 := by
  have hn0 : 0 < N := by linarith
  have h := pow_le_pow_left₀ (by positivity) hm 2
  rw [mul_pow,div_pow,sq_sqrt (by positivity)] at h
  have h1 : N/3 ≤ N^2/(N+2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg a)).trans h
  nlinarith [mul_nonneg hn0.le (sq_nonneg a)]

theorem sections {p : ℝ} (hp : 2 < p) (hg : GaussianInput p) :
    ∃ C : ℝ, 1 ≤ C ∧ Sections p C := by
  have hp' : 0 < p := by linarith
  let c : ℝ := 1/384
  have hc : 0 < c := by norm_num [c]
  let C := max ((c^(p/2))⁻¹ + 1) ((2:ℝ)^p)
  refine ⟨C, le_trans (by linarith [show 0 < (c^(p/2))⁻¹ by positivity] :
    1 ≤ (c^(p/2))⁻¹ + 1) (le_max_left _ _), ?_⟩
  intro b hb
  let N := ⌈((b:ℝ)/c)^(p/2)⌉₊
  have hn : 0 < N := Nat.lt_ceil.mpr (by simp; positivity)
  obtain ⟨M,hm,hk⟩ := hg N hn ((N:ℝ)^(1/p-1/2)) (by positivity) (comparison hp.le hn)
  have hs := dimension hp.le hc hn (Nat.le_ceil (((b:ℝ)/c)^(p/2)))
  obtain ⟨T,ht⟩ := hk b hb (critical (by exact_mod_cast hn) (by positivity) hm hs)
  refine ⟨N, ?_, T, ?_⟩
  · have hb' := Real.one_le_rpow (by exact_mod_cast hb : 1 ≤ (b:ℝ)) (show 0 ≤ p/2 by positivity)
    calc
      (N:ℝ) ≤ ((b:ℝ)/c)^(p/2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ ((c^(p/2))⁻¹ + 1) * (b:ℝ)^(p/2) := by
        rw [Real.div_rpow (by positivity) hc.le, div_eq_mul_inv]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro v
    obtain ⟨h1,h2⟩ := ht v
    have h3 : 0 ≤ eucl v := Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _
    have h4 := Real.rpow_le_rpow h3 h1 hp'.le
    have h5 := Real.rpow_le_rpow (h3.trans h1) h2 hp'.le
    rw [eucl_pow, lp_pow hp'] at h4
    rw [lp_pow hp', Real.mul_rpow (by norm_num) h3, eucl_pow] at h5
    exact ⟨h4, h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _))⟩

#print axioms sections
end RosGaussian
