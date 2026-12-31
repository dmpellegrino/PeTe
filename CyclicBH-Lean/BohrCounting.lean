import BohrExtension

namespace CyclicBH
open Finset

/-- Exact generating function of the interaction order on the finite cyclic cube. -/
theorem cyclicSupportGenerating (q n : ℕ) [NeZero q] (t : ℝ) :
    (∑ p : Fin n → ZMod q, t ^ (supp p).card) =
      (1 + ((q : ℝ) - 1) * t) ^ n := by
  classical
  let a : ZMod q → ℝ := fun k => if k ≠ 0 then t else 1
  have hprod (p : Fin n → ZMod q) : (∏ i, a (p i)) = t ^ (supp p).card := by
    unfold a supp
    rw [← prod_filter, prod_const]
  have ha : (∑ k, a k) = 1 + ((q : ℝ) - 1) * t := by
    have h := sum_erase_add univ a (mem_univ (0 : ZMod q))
    have h1 : (∑ k ∈ (univ.erase (0 : ZMod q)), a k) =
        (q - 1 : ℕ) • t := by
      calc
        _ = ∑ _k ∈ univ.erase (0 : ZMod q), t := by
          apply sum_congr rfl
          intro i hi
          simp [a, ne_of_mem_erase hi]
        _ = _ := by rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    rw [h1, show a 0 = 1 by simp [a], nsmul_eq_mul] at h
    have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
    rw [Nat.cast_sub hq, Nat.cast_one] at h
    linarith
  calc
    _ = ∑ p : Fin n → ZMod q, ∏ i, a (p i) := sum_congr rfl fun p _ => (hprod p).symm
    _ = ∏ _i : Fin n, ∑ k, a k := (Fintype.prod_sum fun _ => a).symm
    _ = _ := by simp [ha]

/-- Exact dual norm of the radial weights excluding the zero frequency. -/
theorem cyclicRadialWeightSum (q n : ℕ) [NeZero q] (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 < s) :
    (∑ p : Fin n → ZMod q, (if p = 0 then 0 else r ^ (supp p).card) ^ s) =
      (1 + ((q : ℝ) - 1) * r ^ s) ^ n - 1 := by
  classical
  have hterm (p : Fin n → ZMod q) :
      (if p = 0 then 0 else r ^ (supp p).card) ^ s +
      (if p = 0 then (1 : ℝ) else 0) = (r ^ s) ^ (supp p).card := by
    by_cases hp : p = 0
    · subst p
      simp [supp, Real.zero_rpow hs.ne']
    · rw [if_neg hp, if_neg hp, add_zero, ← Real.rpow_natCast_mul hr,
        mul_comm ((supp p).card : ℝ) s, Real.rpow_mul hr, Real.rpow_natCast]
  have h := sum_congr (s₁ := (univ : Finset (Fin n → ZMod q))) rfl (fun p _ => hterm p)
  rw [sum_add_distrib, cyclicSupportGenerating] at h
  simp only [sum_ite_eq', mem_univ, if_true] at h
  linarith

/-- Refined sufficient radial criterion for mean-zero functions, evaluated in
closed form by the support generating function. -/
theorem cyclicRadialClosedCriterion (q : ℕ) [NeZero q] {n d : ℕ} (hd : 2 ≤ d)
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ d)
    (hz : fourier (cyc q) f 0 = 0)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : bound q q d *
      ((1 + ((q : ℝ) - 1) * r ^ (2 * (d : ℝ) / (d - 1))) ^ n - 1) ^
      (2 * (d : ℝ) / (d - 1))⁻¹ ≤ 1) :
    (∑ p, ‖fourier (cyc q) f p‖ * r ^ (supp p).card) ≤ ‖f‖ := by
  apply cyclicRadialCriterion q hd f hs hz r hr
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < 2 * (d : ℝ) / (d - 1) := by
    apply div_pos (by positivity)
    linarith
  rw [cyclicRadialWeightSum q n r _ hr hp]
  exact hsmall


#print axioms CyclicBH.cyclicSupportGenerating
#print axioms CyclicBH.cyclicRadialWeightSum
#print axioms CyclicBH.cyclicRadialClosedCriterion

end CyclicBH
