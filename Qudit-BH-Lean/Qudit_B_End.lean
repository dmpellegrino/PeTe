import Qudit_B_Lower_02
import Qudit_B_Expansion
namespace QuditMainIntegration
open Classical QuditExponentSelection QuditExponentDeduction QuditMatrixLeft QuditAmplification QuditLemma31.HS
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 800000

theorem tri_cast (d : ℕ) : ((d*(d+1)/2 : ℕ) : ℝ) = (d:ℝ)*(d+1)/2 := by
  have h : 2 ∣ d*(d+1) := by
    rcases Nat.even_or_odd d with he|ho
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (by simpa using ho.add_odd odd_one)) _
  have hh := congrArg (Nat.cast (R:=ℝ)) (Nat.div_mul_cancel h)
  push_cast at hh
  exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr hh

theorem coeff_pow {N : ℕ} (hn : 0 < N) {u : ℂ} (hu : ‖u‖^2 * N = 1) :
    ‖u‖ = (N : ℝ) ^ (-1/2 : ℝ) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have he := (eq_div_iff hp.ne').mpr hu
  rw [show (-1/2 : ℝ) = -(1/2:ℝ) by ring, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  have ht := congrArg Real.sqrt he
  simpa only [Real.sqrt_sq (norm_nonneg u),one_div, Real.sqrt_inv] using ht

attribute [local instance 10000] decEqUniform

theorem end_lower {K d q n N : ℕ} (hK : 2 ≤ K) (hd : 0 < d) (hq : 0 < q)
    (hqu : q ≤ K) (hql : K ≤ 12288*q) (hn : d ≤ n)
    (X : LocalBasis K n) (hX : BasisValid X)
    (f : Fin N ↪ DegreeWords (Fin n) (Alphabet K) d) (u : Fin N → ℂ)
    (hc : N = q^(d*(d+1)/2)*((K^2-1)/q)^d)
    (hu : ∀ i, ‖u i‖^2 * N = 1) (hb : ‖synth X f u‖ ≤ (128:ℝ)^d) :
    ((1/12288:ℝ)/2/128)^d * (K:ℝ)^(((d:ℝ)+3)/4) ≤ BHConstant K d := by
  have hk := lt_of_lt_of_le (by decide : 0 < 2) hK
  letI : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hk
  have hh : 0 < (K^2-1)/q := by
    have hk' : (0:ℝ) < K := by exact_mod_cast hk
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < K/4) (groupSize hK hq hqu))
  have hp : 0 < N := by rw [hc]; positivity
  let i : Fin N := ⟨0,hp⟩
  have hi : u i ≠ 0 := by
    intro hz
    have h := hu i
    rw [hz,norm_zero] at h
    norm_num at h
  have hq' : (1/12288:ℝ)*K ≤ q := by
    have hh' : (K:ℝ) ≤ 12288*q := by exact_mod_cast hql
    linarith
  have hcard : (Finset.univ.map f).card = N := by simp
  apply lower_of_flat hK hd hn (by norm_num : (0:ℝ) < 1/12288) (by norm_num)
    (by norm_num : (0:ℝ) < 128) hq hq' hqu X (synth X f u) hX
    (synth_exact X hX f u) (synth_positive X hX f u i hi) hb (Finset.univ.map f)
  · rw [hcard,hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
        ← Real.rpow_natCast,tri_cast]
  · rw [hcard]
    exact synth_in X hX f u _ (fun j => coeff_pow hp (hu j))
  · exact synth_out X hX f u

#print axioms end_lower
end
end QuditMainIntegration
