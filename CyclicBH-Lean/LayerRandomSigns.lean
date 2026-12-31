import LayerCounting
import RandomSigns
import SidonEquivalence
import SidonRadius
import FourierSynthesis

namespace CyclicBH
open Finset

/-- Lemma 6.1: signed character polynomial on the exact interaction layer,
with all coefficients of modulus one and the random-sign uniform bound. -/
theorem cyclicLayerRandomSigns (q n d : ℕ) [NeZero q]
    (hq : 2 ≤ q) (hdn : d ≤ n) :
    ∃ f : (Fin n → ZMod q) → ℂ,
      (∀ p, (supp p).card = d → ‖fourier (cyc q) f p‖ = 1) ∧
      (∀ p, (supp p).card ≠ d → fourier (cyc q) f p = 0) ∧
      ‖f‖ ≤ 2 * Real.sqrt ((n.choose d * (q-1)^d : ℕ) *
        ((n : ℝ) * Real.log q + Real.log 8)) := by
  classical
  let L := homogeneousFrequencyLayer q n d
  have hL : 0 < L.card := by
    unfold L
    rw [homogeneousFrequencyLayer_card]
    exact Nat.mul_pos (Nat.choose_pos hdn) (pow_pos (by omega) _)
  haveI : Nonempty ↥L := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; exact hL)
  let a : L → (Fin n → ZMod q) → ℂ := fun i x => ∏ j, cyc q (i.val j) (x j)
  obtain ⟨ε,hε⟩ := finiteSignComplex a (fun i x => by simp [a, norm_prod, cyc_norm])
  let c (p : Fin n → ZMod q) : ℂ := if hp : p ∈ L then (signReal (ε ⟨p,hp⟩) : ℂ) else 0
  let f : (Fin n → ZMod q) → ℂ := fun x => ∑ p, c p * ∏ j, cyc q (p j) (x j)
  have heq (x : Fin n → ZMod q) :
      f x = ∑ i : L, (signReal (ε i) : ℂ) * a i x := by
    unfold f
    calc
      _ = ∑ p ∈ L, c p * ∏ j, cyc q (p j) (x j) := by
        symm
        apply sum_subset (subset_univ _)
        intro p _ hp
        simp [c, hp]
      _ = _ := by
        rw [sum_subtype L (fun _ => Iff.rfl)]
        apply sum_congr rfl
        intro i _
        simp [c, a, i.property]
  have hf (p : Fin n → ZMod q) : fourier (cyc q) f p = c p :=
    cyclicFourierSynthesis q c p
  refine ⟨f, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · have hp' : p ∈ L := mem_filter.mpr ⟨mem_univ _, hp⟩
    rw [hf]
    simp [c, hp', Complex.norm_real, Real.norm_eq_abs, signReal_abs]
  · have hp' : p ∉ L := fun h => hp (mem_filter.mp h).2
    rw [hf]
    simp [c, hp']
  · have hq' : (0 : ℝ) < q := by positivity
    have he : Real.log (8 * (Fintype.card (Fin n → ZMod q) : ℝ)) =
        (n : ℝ) * Real.log q + Real.log 8 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
        Real.log_mul (by norm_num) (pow_ne_zero _ hq'.ne'), Real.log_pow]
      ring
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro x
    rw [heq]
    have h := hε x
    rw [Fintype.card_coe, show L.card = _ from homogeneousFrequencyLayer_card q n d, he] at h
    exact h

/-- The random-sign upper bound on the homogeneous Bohr radius, expressed
using the cardinality of the exact interaction layer. -/
theorem homogeneousBohrUpper (q n d : ℕ) [NeZero q]
    (hq : 2 ≤ q) (hd : 0 < d) (hdn : d ≤ n) :
    homogeneousBohrRadius q n d ≤
      (2 * Real.sqrt ((n.choose d * (q-1)^d : ℕ) *
        ((n : ℝ) * Real.log q + Real.log 8)) / (n.choose d * (q-1)^d : ℕ)) ^
        (d : ℝ)⁻¹ := by
  classical
  let M : ℝ := (n.choose d * (q-1)^d : ℕ)
  let A : ℝ := 2 * Real.sqrt (M * ((n : ℝ) * Real.log q + Real.log 8))
  have hM : 0 < M := by
    unfold M
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hdn) (pow_pos (by omega : (0 : ℕ) < q-1) d)
  have hd' : 0 < (d : ℝ) := by positivity
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨f,h1,h0,hf⟩ := cyclicLayerRandomSigns q n d hq hdn
  have hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card = d := by
    intro p hp
    by_contra h
    exact hp (h0 p h)
  let L := homogeneousFrequencyLayer q n d
  have hsum : (∑ p, ‖fourier (cyc q) f p‖) = M := by
    calc
      _ = ∑ p ∈ L, ‖fourier (cyc q) f p‖ := by
        symm
        apply sum_subset (subset_univ _)
        intro p _ hp
        rw [h0 p (fun he => hp (mem_filter.mpr ⟨mem_univ _, he⟩)), norm_zero]
      _ = ∑ _p ∈ L, (1 : ℝ) := sum_congr rfl (fun p hp => h1 p (mem_filter.mp hp).2)
      _ = M := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        unfold L M
        rw [homogeneousFrequencyLayer_card]
  have hzero : homogeneousBohrAdmissible q n d 0 := by
    refine ⟨le_rfl, zero_le_one, fun g hg => ?_⟩
    rw [homogeneousRadial_eq q g hg 0, zero_pow hd.ne', mul_zero]
    exact norm_nonneg _
  apply csSup_le ⟨0,hzero⟩
  intro r hr
  have h := hr.2.2 f hs
  rw [homogeneousRadial_eq q f hs r, hsum] at h
  have hp : r^d ≤ A/M := (le_div_iff₀ hM).mpr (by simpa only [mul_comm] using h.trans hf)
  have hh := Real.rpow_le_rpow (pow_nonneg hr.1 _) hp (inv_nonneg.mpr hd'.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1, mul_inv_cancel₀ hd'.ne', Real.rpow_one] at hh
  exact hh


/-- The right-hand inequality in Theorem 6.2 in binomial form. -/
theorem homogeneousBohrUpper_binomial (q n d : ℕ) [NeZero q]
    (hq : 2 ≤ q) (hd : 0 < d) (hdn : d ≤ n) :
    homogeneousBohrRadius q n d ≤
      (2 * Real.sqrt ((n : ℝ) * Real.log q + Real.log 8)) ^ (d : ℝ)⁻¹ *
      (n.choose d : ℝ) ^ (-1/(2*(d : ℝ))) * ((q : ℝ)-1) ^ (-(1:ℝ)/2) := by
  let N : ℝ := n.choose d
  let Q : ℝ := (q : ℝ)-1
  let M : ℝ := (n.choose d * (q-1)^d : ℕ)
  let L : ℝ := (n : ℝ) * Real.log q + Real.log 8
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.choose_pos hdn
  have hQ : 0 < Q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    unfold Q; linarith
  have hm : M = N * Q^d := by
    unfold M N Q
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
    rfl
  have hM : 0 < M := by rw [hm]; positivity
  have hd' : 0 < (d : ℝ) := by positivity
  have hsqrt : Real.sqrt M / M = M ^ (-(1:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hM.ne']
    congr 1
    norm_num
  have hform : (2 * Real.sqrt (M * L) / M) ^ (d : ℝ)⁻¹ =
      (2*Real.sqrt L) ^ (d : ℝ)⁻¹ * N ^ (-1/(2*(d : ℝ))) * Q ^ (-(1:ℝ)/2) := by
    rw [Real.sqrt_mul hM.le, show 2 * (Real.sqrt M * Real.sqrt L) / M =
      (2 * Real.sqrt L) * (Real.sqrt M / M) by ring, hsqrt,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hM.le]
    have he : (-(1:ℝ)/2) * (d : ℝ)⁻¹ = -1/(2*(d : ℝ)) := by field_simp
    rw [he, hm, Real.mul_rpow hN.le (pow_nonneg hQ.le _), ← Real.rpow_natCast_mul hQ.le]
    have he' : (d : ℝ)*(-1/(2*(d : ℝ))) = -(1:ℝ)/2 := by field_simp
    rw [he', ← mul_assoc]
  have H := homogeneousBohrUpper q n d hq hd hdn
  change homogeneousBohrRadius q n d ≤ (2*Real.sqrt (M*L)/M) ^ (d:ℝ)⁻¹ at H
  rw [hform] at H
  exact H

/-- Both sides of the homogeneous Bohr-radius estimate in Theorem 6.2. -/
theorem homogeneousBohrTwoSided (q n d : ℕ) [NeZero q]
    (hq : 2 ≤ q) (hd : 0 < d) (hdn : d ≤ n) :
    (optimalUniformBH q d) ^ (-(d : ℝ)⁻¹) *
      (n.choose d : ℝ) ^ (-((d : ℝ)-1)/(2*(d : ℝ)^2)) *
      ((q : ℝ)-1) ^ (-((d : ℝ)-1)/(2*(d : ℝ))) ≤ homogeneousBohrRadius q n d ∧
    homogeneousBohrRadius q n d ≤
      (2 * Real.sqrt ((n : ℝ) * Real.log q + Real.log 8)) ^ (d : ℝ)⁻¹ *
      (n.choose d : ℝ) ^ (-1/(2*(d : ℝ))) * ((q : ℝ)-1) ^ (-(1:ℝ)/2) :=
  ⟨homogeneousBohrLower_binomial q n d hq hd hdn, homogeneousBohrUpper_binomial q n d hq hd hdn⟩


#print axioms CyclicBH.cyclicLayerRandomSigns
#print axioms CyclicBH.homogeneousBohrUpper
#print axioms CyclicBH.homogeneousBohrUpper_binomial
#print axioms CyclicBH.homogeneousBohrTwoSided

end CyclicBH
