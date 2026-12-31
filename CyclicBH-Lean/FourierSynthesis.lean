import CyclicBH_V08

namespace CyclicBH
open Finset

/-- Fourier transform is the inverse of character synthesis. -/
theorem cyclicFourierSynthesis (q : ℕ) [NeZero q] {n : ℕ}
    (a : (Fin n → ZMod q) → ℂ) (p : Fin n → ZMod q) :
    fourier (cyc q) (fun z => ∑ k, a k * ∏ j, cyc q (k j) (z j)) p = a p := by
  let f (z : Fin n → ZMod q) := ∑ k, a k * ∏ j, cyc q (k j) (z j)
  let C (k : Fin n → ZMod q) := fourier (cyc q) f k - a k
  have hzero (z : Fin n → ZMod q) : ∑ k, C k * ∏ j, cyc q (k j) (z j) = 0 := by
    unfold C
    simp only [sub_mul, sum_sub_distrib]
    rw [fourierInversion (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q)
      (fun a b => by unfold cyc; rw [mul_comm a b]) f z]
    exact sub_self _
  have h := modeEnergy (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q) C
  simp_rw [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero] at h
  have hcard : 0 < (Fintype.card (Fin n → ZMod q) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : ∑ k, ‖C k‖^2 = 0 := (mul_eq_zero.mp h).resolve_left hcard.ne'
  have hp : ‖C p‖^2 ≤ 0 := by
    rw [← hs]
    exact single_le_sum (fun k _ => sq_nonneg ‖C k‖) (mem_univ p)
  have hp' : ‖C p‖=0 := by nlinarith only [hp, sq_nonneg ‖C p‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hp')

end CyclicBH

#print axioms CyclicBH.cyclicFourierSynthesis
