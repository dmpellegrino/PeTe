import CyclicBH_V09

/-! Finite Potts kernel, its exact Fourier multiplier, and the reduction
from sharp real hypercontractivity to the complex low-interaction estimate. -/
namespace CyclicBH
open Finset

noncomputable def pottsKernel (q : ℕ) [NeZero q] (ρ : ℝ) (a b : ZMod q) : ℝ :=
  ρ * (if a = b then 1 else 0) + (1-ρ)/(q:ℝ)

theorem pottsKernel_nonneg (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a b : ZMod q) : 0 ≤ pottsKernel q ρ a b := by
  unfold pottsKernel
  split_ifs <;> positivity

theorem pottsKernel_sum (q : ℕ) [NeZero q] (ρ : ℝ) (a : ZMod q) :
    ∑ b, pottsKernel q ρ a b = 1 := by
  classical
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold pottsKernel
  rw [sum_add_distrib, ← mul_sum]
  simp [ZMod.card, nsmul_eq_mul, hq, mul_div_cancel₀]

/-- Character `k` has eigenvalue one for k=0 and rho otherwise. -/
theorem pottsKernel_char (q : ℕ) [NeZero q] (ρ : ℝ) (k a : ZMod q) :
    (∑ b, (pottsKernel q ρ a b : ℂ) * cyc q k b) =
      (if k = 0 then 1 else (ρ:ℂ)) * cyc q k a := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [cyc_zero, ← Complex.ofReal_sum, pottsKernel_sum]
  have hsum : ∑ b, cyc q k b = 0 := characterZero _ (cyc_add q k) (by
    intro h
    exact hk ((cyc_inj q) (h.trans (cyc_zero q).symm)))
  rw [if_neg hk]
  unfold pottsKernel
  push_cast
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  rw [hsum, mul_zero, add_zero]
  congr 1
  symm
  rw [sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

noncomputable def pottsProd (q : ℕ) [NeZero q] {n : ℕ} (ρ : ℝ)
    (x y : Fin n → ZMod q) : ℝ :=
  ∏ j, pottsKernel q ρ (x j) (y j)

noncomputable def pottsApply (q : ℕ) [NeZero q] {n : ℕ} (ρ : ℝ)
    (f : (Fin n → ZMod q) → ℂ) (x : Fin n → ZMod q) : ℂ :=
  ∑ y, (pottsProd q ρ x y : ℂ) * f y

theorem pottsProd_nonneg (q : ℕ) [NeZero q] {n : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x y : Fin n → ZMod q) :
    0 ≤ pottsProd q ρ x y :=
  prod_nonneg fun _ _ => pottsKernel_nonneg q hρ hρ1 _ _

theorem pottsProd_sum (q : ℕ) [NeZero q] {n : ℕ} (ρ : ℝ) (x : Fin n → ZMod q) :
    ∑ y, pottsProd q ρ x y = 1 := by
  classical
  unfold pottsProd
  rw [← Fintype.prod_sum (fun i b => pottsKernel q ρ (x i) b)]
  simp [pottsKernel_sum]

theorem potts_apply_character (q : ℕ) [NeZero q] {n : ℕ} (ρ : ℝ)
    (p x : Fin n → ZMod q) :
    pottsApply q ρ (fun y => ∏ j, cyc q (p j) (y j)) x =
      (ρ:ℂ)^(supp p).card * ∏ j, cyc q (p j) (x j) := by
  classical
  unfold pottsApply pottsProd
  push_cast
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => (pottsKernel q ρ (x j) b:ℂ) * cyc q (p j) b)]
  simp_rw [pottsKernel_char, prod_mul_distrib]
  congr 1
  unfold supp
  have he : (fun j : Fin n => if p j = 0 then (1:ℂ) else (ρ:ℂ)) =
      (fun j : Fin n => if p j ≠ 0 then (ρ:ℂ) else 1) := by
    funext j
    by_cases h : p j = 0 <;> simp [h]
  rw [he]
  rw [← prod_filter, prod_const]

/-- The exact product Fourier multiplier (3.3). -/
theorem pottsApply_synthesis (q : ℕ) [NeZero q] {n : ℕ} (ρ : ℝ)
    (a : (Fin n → ZMod q) → ℂ) (x : Fin n → ZMod q) :
    pottsApply q ρ (fun y => ∑ p, a p * ∏ j, cyc q (p j) (y j)) x =
      ∑ p, (a p * (ρ:ℂ)^(supp p).card) * ∏ j, cyc q (p j) (x j) := by
  unfold pottsApply
  simp_rw [mul_sum, mul_left_comm ((pottsProd q ρ x _ : ℝ):ℂ)]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum]
  change a p * pottsApply q ρ (fun y => ∏ j, cyc q (p j) (y j)) x = _
  rw [potts_apply_character, mul_assoc]

theorem pottsFourierMultiplier (q : ℕ) [NeZero q] {n : ℕ} (ρ : ℝ)
    (f : (Fin n → ZMod q) → ℂ) (p : Fin n → ZMod q) :
    fourier (cyc q) (pottsApply q ρ f) p =
      fourier (cyc q) f p * (ρ:ℂ)^(supp p).card := by
  let a := fourier (cyc q) f
  have hf : f = fun y => ∑ k, a k * ∏ j, cyc q (k j) (y j) := by
    funext y
    exact (fourierInversion (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q)
      (fun k z => by unfold cyc; rw [mul_comm k z]) f y).symm
  have hnoise : pottsApply q ρ f = fun y =>
      ∑ k, (a k * (ρ:ℂ)^(supp k).card) * ∏ j, cyc q (k j) (y j) := by
    conv_lhs => rw [hf]
    funext y
    exact pottsApply_synthesis q ρ a y
  rw [hnoise, cyclicFourierSynthesis]

/-- Positive-kernel domination for complex functions (Appendix A.2). -/
theorem pottsComplex_domination (q : ℕ) [NeZero q] {n : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (Fin n → ZMod q) → ℂ)
    (x : Fin n → ZMod q) :
    ‖pottsApply q ρ f x‖ ≤ ∑ y, pottsProd q ρ x y * ‖f y‖ := by
  unfold pottsApply
  refine (norm_sum_le _ _).trans_eq ?_
  apply sum_congr rfl
  intro y _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pottsProd_nonneg q hρ hρ1 x y)]

/-- Squared L2 Parseval in the precise uniform-probability normalization;
the cardinal factor is kept outside the sum to avoid division by zero. -/
theorem cyclicParseval (q : ℕ) [NeZero q] {n : ℕ} (f : (Fin n → ZMod q) → ℂ) :
    (Fintype.card (Fin n → ZMod q) : ℝ) * (∑ p, ‖fourier (cyc q) f p‖^2) =
      ∑ y, ‖f y‖^2 := by
  have h := modeEnergy (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q) (fourier (cyc q) f)
  simp_rw [fourierInversion (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q)
    (fun a b => by unfold cyc; rw [mul_comm a b])] at h
  exact h

/-- Noise-energy lower estimate on interaction support at most k, giving
the exact loss ρ^(-k) after taking square roots. -/
theorem pottsEnergy_lower (q : ℕ) [NeZero q] {n k : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ k) :
    ρ^(2*k) * (∑ y, ‖f y‖^2) ≤ ∑ y, ‖pottsApply q ρ f y‖^2 := by
  rw [← cyclicParseval q f, ← cyclicParseval q (pottsApply q ρ f)]
  simp_rw [pottsFourierMultiplier, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hρ]
  rw [← mul_assoc, mul_comm (ρ^(2*k)), mul_assoc, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro p _
  by_cases hp : fourier (cyc q) f p = 0
  · simp [hp]
  · have hpow := pow_le_pow_of_le_one hρ hρ1 (hs p hp)
    have hpow2 := pow_le_pow_left₀ (pow_nonneg hρ _) hpow 2
    rw [← pow_mul, mul_comm k 2] at hpow2
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left hpow2 (sq_nonneg _)

/-- Real sharp hypercontractivity at the specified noise parameter, written
in finite, normalized form. This is an explicit classical input from
Proposition 3.1/Appendix A, not an axiom. -/
def RealPottsHC (q n : ℕ) [NeZero q] (p ρ : ℝ) : Prop :=
  ∀ g : (Fin n → ZMod q) → ℝ, (∀ y, 0 ≤ g y) →
    (∑ x, (∑ y, pottsProd q ρ x y * g y)^2) ≤
      (Fintype.card (Fin n → ZMod q) : ℝ) *
      ((∑ y, (g y)^p) / (Fintype.card (Fin n → ZMod q) : ℝ)) ^ (2/p)

/-- Complex-valued hypercontractivity follows from the real nonnegative case,
with its identical exponent and noise parameter. -/
theorem pottsComplexHC (q n : ℕ) [NeZero q] {p ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc : RealPottsHC q n p ρ)
    (f : (Fin n → ZMod q) → ℂ) :
    (∑ y, ‖pottsApply q ρ f y‖^2) ≤
      (Fintype.card (Fin n → ZMod q) : ℝ) *
      ((∑ y, ‖f y‖^p) / (Fintype.card (Fin n → ZMod q) : ℝ)) ^ (2/p) := by
  refine le_trans ?_ (hc (fun y => ‖f y‖) (fun _ => norm_nonneg _))
  exact sum_le_sum (fun x _ => pow_le_pow_left₀ (norm_nonneg _)
    (pottsComplex_domination q hρ hρ1 f x) 2)

/-- The normalized Lp to L2 estimate of Corollary 3.2, conditional only on
the sharp real hypercontractive estimate at rho. -/
theorem pottsLowInteraction (q n k : ℕ) [NeZero q] {p ρ : ℝ}
    (_hp : 0 < p) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : RealPottsHC q n p ρ)
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ z, fourier (cyc q) f z ≠ 0 → (supp z).card ≤ k) :
    Real.sqrt ((∑ y, ‖f y‖^2) / (Fintype.card (Fin n → ZMod q) : ℝ)) ≤
      (ρ^k)⁻¹ * ((∑ y, ‖f y‖^p) / (Fintype.card (Fin n → ZMod q) : ℝ)) ^ (1/p) := by
  let N : ℝ := Fintype.card (Fin n → ZMod q)
  let A : ℝ := (∑ y, ‖f y‖^2)/N
  let B : ℝ := (∑ y, ‖f y‖^p)/N
  have hN : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := Fin n → ZMod q))
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have h := (pottsEnergy_lower q hρ.le hρ1 f hs).trans
    (pottsComplexHC q n hρ.le hρ1 hc f)
  change ρ^(2*k) * (∑ y, ‖f y‖^2) ≤ N * B^(2/p) at h
  have h' : ρ^(2*k)*A ≤ B^(2/p) := by
    apply (mul_le_mul_iff_right₀ hN).mp
    unfold A
    rw [mul_left_comm N, mul_comm N, div_mul_cancel₀ _ hN.ne']
    exact h
  have hsq : (ρ^k * Real.sqrt A)^2 ≤ (B^(1/p))^2 := by
    rw [mul_pow, Real.sq_sqrt hA, ← pow_mul, mul_comm k 2,
      ← Real.rpow_mul_natCast hB]
    rw [show (1/p)*((2:ℕ):ℝ) = 2/p by push_cast; ring]
    exact h'
  have hh := le_of_sq_le_sq hsq (Real.rpow_nonneg hB _)
  change Real.sqrt A ≤ (ρ^k)⁻¹ * B^(1/p)
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (pow_pos hρ _)).mpr (by simpa only [mul_comm] using hh)

/-- The exact exponent in (3.5), with rho=(p-1)^gamma. -/
theorem pottsLowInteraction_sharp (q n k : ℕ) [NeZero q] (hq : 2 ≤ q)
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hc : RealPottsHC q n p ((p-1)^(gammaPotts q)))
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ z, fourier (cyc q) f z ≠ 0 → (supp z).card ≤ k) :
    Real.sqrt ((∑ y, ‖f y‖^2) / (Fintype.card (Fin n → ZMod q) : ℝ)) ≤
     (p-1)^(-gammaPotts q*(k:ℝ)) *
      ((∑ y, ‖f y‖^p) / (Fintype.card (Fin n → ZMod q) : ℝ)) ^ (1/p) := by
  have hb : 0 < p-1 := by linarith
  have hρ : 0 < (p-1)^gammaPotts q := Real.rpow_pos_of_pos hb _
  have hρ1 : (p-1)^gammaPotts q ≤ 1 :=
    Real.rpow_le_one hb.le (by linarith) (gammaPotts_pos q hq).le
  have h := pottsLowInteraction q n k (by linarith : 0 < p) hρ hρ1 hc f hs
  rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_neg hb.le] at h
  simpa only [neg_mul] using h

/-- The row estimate with the specific BH exponent and exact factor (3.6)
used in the block recurrence. -/
theorem pottsBHRow (q n d m : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hm : 2 ≤ m)
    (hc : RealPottsHC q n (2*(m:ℝ)/(m+1))
      ((2*(m:ℝ)/(m+1)-1)^(gammaPotts q)))
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ z, fourier (cyc q) f z ≠ 0 → (supp z).card ≤ d-m) :
    Real.sqrt ((∑ y, ‖f y‖^2) / (Fintype.card (Fin n → ZMod q) : ℝ)) ≤
      (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d-m:ℕ):ℝ)) *
      ((∑ y, ‖f y‖^(2*(m:ℝ)/(m+1))) /
        (Fintype.card (Fin n → ZMod q) : ℝ)) ^ (1/(2*(m:ℝ)/(m+1))) := by
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 1 < 2*(m:ℝ)/(m+1) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hp2 : 2*(m:ℝ)/(m+1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have H := pottsLowInteraction_sharp q n (d-m) hq hp hp2 hc f hs
  have ha : 2*(m:ℝ)/(m+1)-1 = ((m:ℝ)-1)/(m+1) := by field_simp; ring
  have hbase : 0 ≤ ((m:ℝ)-1)/(m+1) := div_nonneg (by linarith) (by positivity)
  rw [ha, neg_mul, Real.rpow_neg hbase, ← Real.inv_rpow hbase, inv_div] at H
  exact H

/-- Sharp complete-graph log-Sobolev constant in the manuscript convention.
We certify its algebraic conversion to the parameter gamma, not the
classical sharp log-Sobolev inequality itself. -/
noncomputable def pottsLambda (q : ℕ) : ℝ :=
  if q = 2 then 1 else ((q:ℝ)-2)/(((q:ℝ)-1)*Real.log ((q:ℝ)-1))

theorem pottsLambda_pos (q : ℕ) (hq : 2 ≤ q) : 0 < pottsLambda q := by
  unfold pottsLambda
  split
  · norm_num
  · rename_i h
    have hq3 : (3:ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
    have hlog : 0 < Real.log ((q:ℝ)-1) := Real.log_pos (by linarith)
    have hq2 : 0 < (q:ℝ)-2 := by linarith
    exact div_pos hq2 (mul_pos (by linarith) hlog)

theorem pottsGamma_lambda (q : ℕ) (hq : 2 ≤ q) :
    gammaPotts q = (q:ℝ)/(4*((q:ℝ)-1)*pottsLambda q) := by
  by_cases h : q=2
  · subst q
    norm_num [gammaPotts, pottsLambda]
  · have hq3 : (3:ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
    have hlog : 0 < Real.log ((q:ℝ)-1) := Real.log_pos (by linarith)
    have hq1 : 0 < (q:ℝ)-1 := by linarith
    have hq2 : 0 < (q:ℝ)-2 := by linarith
    simp only [gammaPotts, pottsLambda, if_neg h]
    field_simp

/-- The noise parameter at the Gross time (Appendix A.2). -/
theorem pottsGrossTime (q : ℕ) (hq : 2 ≤ q) (p : ℝ) (hp : 1 < p) :
    Real.exp (-(q:ℝ)/((q:ℝ)-1) * (1/(4*pottsLambda q)*Real.log (1/(p-1)))) =
      (p-1)^(gammaPotts q) := by
  have hb : 0 < p-1 := by linarith
  have hq1 : 0 < (q:ℝ)-1 := by linarith [(show (2:ℝ) ≤ q by exact_mod_cast hq)]
  have hl := pottsLambda_pos q hq
  rw [Real.rpow_def_of_pos hb, pottsGamma_lambda q hq, Real.log_div one_ne_zero hb.ne', Real.log_one, zero_sub]
  congr 1
  field_simp

/-- Fubini and the sharp Potts row estimate in (4.6)–(4.8).
The hypotheses record the exact Fourier/Parseval row representation
and the lower-order BH bound; the latter is encoded in the uniform
quantity M (before the polarization bound). -/
theorem sharpPottsBlock {I J : Type} [Fintype I] [Fintype J]
    (q n d m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hc : RealPottsHC q n (2*(m:ℝ)/(m+1))
      ((2*(m:ℝ)/(m+1)-1)^(gammaPotts q)))
    (C : I → J → ℂ) (g : I → (Fin n → ZMod q) → ℂ)
    (he : ∀ i, (Fintype.card (Fin n → ZMod q) : ℝ) *
      (∑ j, ‖C i j‖^2) = ∑ y, ‖g i y‖^2)
    (hs : ∀ i z, fourier (cyc q) (g i) z ≠ 0 → (supp z).card ≤ d-m)
    (M : ℝ) (hM : 0 ≤ M)
    (hcol : ∀ y, (∑ i, ‖g i y‖^(2*(m:ℝ)/(m+1))) ≤ M^(2*(m:ℝ)/(m+1))) :
    (∑ i, (∑ j, ‖C i j‖^2) ^ ((m:ℝ)/(m+1))) ^ (1/(2*(m:ℝ)/(m+1))) ≤
      (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d-m:ℕ):ℝ)) * M := by
  let p : ℝ := 2*(m:ℝ)/(m+1)
  let K : ℝ := (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d-m:ℕ):ℝ))
  let N : ℝ := Fintype.card (Fin n → ZMod q)
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < p := by unfold p; positivity
  have hK : 0 ≤ K := by unfold K; exact Real.rpow_nonneg (div_nonneg (by positivity) (by linarith)) _
  have hN : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := Fin n → ZMod q))
  have hrow (i : I) : (∑ j, ‖C i j‖^2)^((m:ℝ)/(m+1)) ≤
      K^p * ((∑ y, ‖g i y‖^p)/N) := by
    have H := pottsBHRow q n d m hq hm hc (g i) (hs i)
    change Real.sqrt ((∑ y, ‖g i y‖^2)/N) ≤ K * ((∑ y, ‖g i y‖^p)/N)^(1/p) at H
    rw [← he i, show (Fintype.card (Fin n → ZMod q):ℝ) = N from rfl,
      mul_comm N, mul_div_cancel_right₀ _ hN.ne'] at H
    have hBg : 0 ≤ (∑ y, ‖g i y‖^p)/N := div_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hN.le
    have H' := Real.rpow_le_rpow (Real.sqrt_nonneg _) H hp.le
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sum_nonneg fun _ _ => sq_nonneg _),
      Real.mul_rpow hK (Real.rpow_nonneg hBg _),
      ← Real.rpow_mul hBg, div_mul_cancel₀ _ hp.ne', Real.rpow_one] at H'
    rw [show (1/2:ℝ)*p = (m:ℝ)/(m+1) by unfold p; ring] at H'
    exact H'
  have hsum : (∑ i, (∑ j, ‖C i j‖^2)^((m:ℝ)/(m+1))) ≤ (K*M)^p := by
    calc
      _ ≤ ∑ i, K^p * ((∑ y, ‖g i y‖^p)/N) := sum_le_sum (fun i _ => hrow i)
      _ = K^p * ((∑ y, ∑ i, ‖g i y‖^p)/N) := by rw [← mul_sum, ← sum_div, sum_comm]
      _ ≤ K^p * M^p := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hK _)
        apply (div_le_iff₀ hN).mpr
        have hcol' (y : Fin n → ZMod q) : (∑ i, ‖g i y‖^p) ≤ M^p := hcol y
        have H := sum_le_sum (s := (univ : Finset (Fin n → ZMod q))) (fun y _ => hcol' y)
        rw [sum_const, card_univ, nsmul_eq_mul] at H
        simpa only [N, mul_comm (M^p)] using H
      _ = _ := (Real.mul_rpow hK hM).symm
  change (∑ i, (∑ j, ‖C i j‖^2)^((m:ℝ)/(m+1)))^(1/p) ≤ K*M
  have H := Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _) hsum
      (by positivity : 0 ≤ 1/p)
  rw [one_div, Real.rpow_rpow_inv (mul_nonneg hK hM) hp.ne'] at H
  simpa only [one_div] using H

end CyclicBH
#print axioms CyclicBH.sharpPottsBlock
#print axioms CyclicBH.pottsBHRow
#print axioms CyclicBH.pottsLambda_pos
#print axioms CyclicBH.pottsGamma_lambda
#print axioms CyclicBH.pottsGrossTime
#print axioms CyclicBH.pottsComplexHC
#print axioms CyclicBH.pottsLowInteraction
#print axioms CyclicBH.pottsLowInteraction_sharp
#print axioms CyclicBH.pottsApply_synthesis
#print axioms CyclicBH.pottsFourierMultiplier
#print axioms CyclicBH.pottsComplex_domination
#print axioms CyclicBH.cyclicParseval
#print axioms CyclicBH.pottsEnergy_lower
#print axioms CyclicBH.pottsKernel_nonneg
#print axioms CyclicBH.pottsKernel_sum
#print axioms CyclicBH.pottsKernel_char
#print axioms CyclicBH.pottsProd_nonneg
#print axioms CyclicBH.pottsProd_sum
#print axioms CyclicBH.potts_apply_character
