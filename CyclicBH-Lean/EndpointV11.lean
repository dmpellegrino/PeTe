import PottsV10
import RecurrenceV10

/-! Endpoint interpolation from the exact Potts L^(3/2)-L² inequality. -/
namespace CyclicBH
open Finset

/-- Finite Cauchy–Schwarz in the normalized probability convention. -/
theorem endpointMomentCS {I : Type*} [Fintype I] [Nonempty I]
    (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ((∑ i, u i ^ (3/2:ℝ)) / (Fintype.card I : ℝ))^2 ≤
      ((∑ i, u i) / (Fintype.card I : ℝ)) *
      ((∑ i, u i^2) / (Fintype.card I : ℝ)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (u i)) (fun i => u i)
  have he (i : I) : Real.sqrt (u i) * u i = u i ^ (3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      u i ^ (1/2:ℝ) * u i = u i ^ (1/2:ℝ) * u i ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = u i ^ (3/2:ℝ) := by rw [← Real.rpow_add_of_nonneg (hu i) (by norm_num) (by norm_num)]; norm_num
  simp only [he, Real.sq_sqrt (hu _)] at h
  have hN : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Purely numerical endpoint interpolation, including the zero case. -/
theorem endpointInterpolation (L B A C : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hcs : B^2 ≤ L*A)
    (hhc : Real.sqrt A ≤ C * B^(2/3:ℝ)) :
    Real.sqrt A ≤ C^3 * L := by
  rcases hA.eq_or_lt with hz | hp
  · rw [← hz, Real.sqrt_zero]
    positivity
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg A) hhc 3
  rw [mul_pow, ← Real.rpow_mul_natCast hB] at hpow
  norm_num at hpow
  rw [show (3:ℕ) = 2+1 by decide, pow_add, Real.sq_sqrt hA, pow_one] at hpow
  have h := hpow.trans (mul_le_mul_of_nonneg_left hcs (pow_nonneg hC 3))
  apply le_of_mul_le_mul_left _ hp
  calc
    A * Real.sqrt A ≤ C^3 * (L*A) := h
    _ = A * (C^3*L) := by ring

/-- Lemma 4.5 with the precise factor 2^(3 gamma k), conditional only on
the sharp real Potts input at p=3/2. -/
theorem pottsEndpoint (q n k : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hc : RealPottsHC q n (3/2) ((3/2-1)^(gammaPotts q)))
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ z, fourier (cyc q) f z ≠ 0 → (supp z).card ≤ k) :
    Real.sqrt ((∑ y, ‖f y‖^2) / (Fintype.card (Fin n → ZMod q) : ℝ)) ≤
      (2:ℝ)^(3*gammaPotts q*(k:ℝ)) *
      ((∑ y, ‖f y‖) / (Fintype.card (Fin n → ZMod q) : ℝ)) := by
  have h := pottsLowInteraction_sharp q n k hq (by norm_num : (1:ℝ) < 3/2)
    (by norm_num : (3/2:ℝ) ≤ 2) hc f hs
  have hn : (3/2-1:ℝ) = 2⁻¹ := by norm_num
  rw [hn, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    neg_mul, neg_neg] at h
  have h' : (1/(3/2):ℝ) = 2/3 := by norm_num
  rw [h'] at h
  have H := endpointInterpolation _ _ _ _
    (by positivity) (by positivity) (by positivity) (by positivity)
    (endpointMomentCS (fun y => ‖f y‖) (fun _ => norm_nonneg _)) h
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at H
  convert H using 2
  push_cast
  ring

end CyclicBH

namespace CyclicBH
open Finset

/-- Endpoint row sum, with no loss from the number of rows. -/
theorem sharpPottsEndpointBlock {I J : Type} [Fintype I] [Fintype J]
    (q n d : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hc : RealPottsHC q n (3/2) ((3/2-1)^(gammaPotts q)))
    (C : I → J → ℂ) (g : I → (Fin n → ZMod q) → ℂ)
    (he : ∀ i, (Fintype.card (Fin n → ZMod q) : ℝ) *
      (∑ j, ‖C i j‖^2) = ∑ y, ‖g i y‖^2)
    (hs : ∀ i z, fourier (cyc q) (g i) z ≠ 0 → (supp z).card ≤ d-1)
    (M : ℝ) (hcol : ∀ y, (∑ i, ‖g i y‖) ≤ M) :
    ∑ i, (∑ j, ‖C i j‖^2)^((1:ℝ)/2) ≤
      (2:ℝ)^(3*gammaPotts q*((d-1:ℕ):ℝ)) * M := by
  let K : ℝ := (2:ℝ)^(3*gammaPotts q*((d-1:ℕ):ℝ))
  let N : ℝ := Fintype.card (Fin n → ZMod q)
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := Fin n → ZMod q)
  have hrow (i : I) : (∑ j, ‖C i j‖^2)^((1:ℝ)/2) ≤
      K*((∑ y, ‖g i y‖)/N) := by
    have H := pottsEndpoint q n (d-1) hq hc (g i) (hs i)
    change Real.sqrt ((∑ y, ‖g i y‖^2)/N) ≤ K*((∑ y, ‖g i y‖)/N) at H
    rw [← he i, show (Fintype.card (Fin n → ZMod q):ℝ) = N from rfl,
      mul_comm N, mul_div_cancel_right₀ _ hN.ne', Real.sqrt_eq_rpow] at H
    exact H
  change _ ≤ K*M
  calc
    _ ≤ ∑ i, K*((∑ y, ‖g i y‖)/N) := sum_le_sum (fun i _ => hrow i)
    _ = K*((∑ y, ∑ i, ‖g i y‖)/N) := by rw [← mul_sum, ← sum_div, sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold K; positivity)
      apply (div_le_iff₀ hN).mpr
      have H := sum_le_sum (s := (univ : Finset (Fin n → ZMod q))) (fun y _ => hcol y)
      rw [sum_const, card_univ, nsmul_eq_mul] at H
      simpa only [N, mul_comm M] using H

end CyclicBH

namespace CyclicBH
open Finset
theorem mixedStepEndpoint {I : Type} [Fintype I] {n d q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hd1 : 1 ≤ d)
    (hc : RealPottsHC q n (3/2) ((3/2-1)^(gammaPotts q)))
    (B : ℝ) (_hB : 0 < B) (ih : BH (cyc q) n 1 B)
    (u : I → Fin n → ZMod q) (hd : ∀ i, (supp (u i)).card ≤ d)
    (a : I → ℂ) (M : ℝ) (hM : 0 < M)
    (hf : ∀ z : Fin n → ZMod q, ‖∑ i, a i * ∏ j, cyc q (u i j) (z j)‖ ≤ M) :
    ∑ r, (∑ s, ‖splitMatrix d 1 u a r s‖^2)^((1:ℝ)/2) ≤
      ((2:ℝ)^(3*gammaPotts q*((d-1:ℕ):ℝ))) * (Nat.choose (2*d) 2:ℝ) * B * M := by
  let C := splitMatrix d 1 u a
  let g := fun r (y : Fin n → ZMod q) => ∑ s, C r s * ∏ j, cyc q (s j) (y j)
  let P := (Nat.choose (2*d) 2:ℝ)*M
  have hchoose : 0 < (Nat.choose (2*d) 2:ℝ) := by
    exact_mod_cast (Nat.choose_pos (show 2 ≤ 2*d by omega))
  have hP : 0 < P := by unfold P; positivity
  have H (y : Fin n → ZMod q) : ∑ r, ‖g r y‖ ≤ B*P := by
    have h := ih (fun r => g r y) ?_ P hP ?_
    · norm_num at h; exact h
    · intro r hr
      by_contra hbad
      apply hr
      apply sum_eq_zero
      intro s _
      have h0 : C r s = 0 := by
        by_contra hh
        exact hbad (splitDegree d 1 u a hd r s hh).1
      rw [h0,zero_mul]
    · intro x
      unfold g C
      rw [splitPolar d 1 u a (cyc q) (cyc_zero q) x y]
      refine polarBoundExact _ _ _ _ hd ?_ M hM.le hf x y 1 hd1
      intro i j hj
      have h0 : u i j = 0 := by simpa [supp] using hj
      simp [h0,cyc_zero]
  have hrows (r s : Fin n → ZMod q) :
      fourier (cyc q) (g r) s ≠ 0 → (supp s).card ≤ d-1 := by
    intro hne
    have he : fourier (cyc q) (g r) s = C r s := by
      dsimp [g]
      rw [cyclicFourierSynthesis]
    rw [he] at hne
    exact (splitDegree d 1 u a hd r s hne).2
  have E := sharpPottsEndpointBlock q n d hq hc C g
    (fun r => modeEnergy (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q) (C r))
    hrows (B*P) H
  convert E using 1
  unfold P
  ring

end CyclicBH

namespace CyclicBH
open Finset
/-- Proposition 4.6: precise coarse recurrence, with only sharp real HC
at p=3/2 as input. The partition into singleton blocks is sufficient. -/
theorem optimalEndpointRecurrence (q d : ℕ) [NeZero q] (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hc : ∀ n, RealPottsHC q n (3/2) ((3/2-1)^(gammaPotts q))) :
    optimalUniformBH q d ≤ optimalUniformBH q 1 *
      (2:ℝ)^(3*gammaPotts q*((d:ℝ)-1)) * (Nat.choose (2*d) 2:ℝ) := by
  have hB := optimalUniformBH_admissible q (show 0 < 1 by decide)
  have hBpos : 0 < optimalUniformBH q 1 :=
    zero_lt_one.trans_le (optimalUniformBH_bounds q (show 0 < 1 by decide)).1
  let D := (2:ℝ)^(3*gammaPotts q*((d-1:ℕ):ℝ)) *
      (Nat.choose (2*d) 2:ℝ) * optimalUniformBH q 1
  have hchoose : 0 < (Nat.choose (2*d) 2:ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ 2*d by omega)
  have hDpos : 0 < D := by unfold D; positivity
  have hm : D ∈ admissibleUniformBH q d := by
    refine ⟨hDpos.le, ?_⟩
    intro n a hs M hM hf
    classical
    let P := fun p => a p ≠ 0
    let u : Subtype P → Fin n → ZMod q := Subtype.val
    have hu : Function.Injective u := Subtype.val_injective
    have hdeg : ∀ i, (supp (u i)).card ≤ d := fun i => hs _ i.property
    have hF (z : Fin n → ZMod q) : ‖∑ i, a (u i) * ∏ j, cyc q (u i j) (z j)‖ ≤ M := by
      have H := hf z
      rw [← Fintype.sum_subtype_add_sum_subtype P, sum_eq_zero (s := (univ : Finset {p // ¬ P p})), add_zero] at H
      · exact H
      · intro i _
        rw [show a i.val = 0 from not_ne_iff.mp i.property, zero_mul]
    rw [← Fintype.sum_subtype_add_sum_subtype P, sum_eq_zero (s := (univ : Finset {p // ¬ P p})), add_zero]
    · haveI : NeZero d := ⟨by omega⟩
      refine packBound (fun _ : Fin d => 1) (by simp) (fun _ => by decide)
        u hu hdeg (fun i => a (u i)) (D*M) (by positivity) ?_
      intro j
      have H := mixedStepEndpoint hq hd (hc n) _ hBpos (hB.2 n) u hdeg (fun i => a (u i)) M hM hF
      norm_num
      exact H
    · intro i _
      rw [show a i.val = 0 from not_ne_iff.mp i.property, norm_zero, Real.zero_rpow (by positivity)]
  have H := csInf_le ⟨1, fun _ hb => admissibleUniformBH_ge_one q (by omega) hb⟩ hm
  change optimalUniformBH q d ≤ D at H
  unfold D at H
  rw [Nat.cast_sub hd, Nat.cast_one] at H
  exact H.trans_eq (by ring)
end CyclicBH
