import CyclicBH_V08

/-! Explicit finite upper estimates for the numerical step in Lemma 4.7 and
the proof of Theorem A of Pellegrino–Raposo. The recurrence in Proposition 4.3
and its sharp Potts input remain hypotheses in the final reduction below.
-/

namespace CyclicBH
open Finset

/-- The sharp binomial upper estimate, without using Stirling asymptotics. -/
theorem choose_log_upper (d m : ℕ) (hm : 0 < m) (hmd : m ≤ d) :
    Real.log ((Nat.choose (2*d) (2*m) : ℕ) : ℝ) ≤
      2*(m:ℝ)*Real.log ((d:ℝ)/m) + 2*(m:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd' : (0:ℝ) < d := by exact_mod_cast hm.trans_le hmd
  have hbin : 0 < Nat.choose (2*d) (2*m) :=
    Nat.choose_pos (by omega)
  have hbin' : (0:ℝ) < Nat.choose (2*d) (2*m) := by exact_mod_cast hbin
  have h1 := Nat.choose_le_pow_div (α := ℝ) (2*m) (2*d)
  have h2 := Real.pow_div_factorial_le_exp (2*(m:ℝ)) (by positivity) (2*m)
  push_cast at h1
  have hfac : (0:ℝ) < (2*m).factorial := by positivity
  have he : (2*(d:ℝ))^(2*m) / ((2*m).factorial:ℝ) =
      ((d:ℝ)/m)^(2*m) * ((2*(m:ℝ))^(2*m) / ((2*m).factorial:ℝ)) := by
    rw [← mul_div_assoc, ← mul_pow]
    congr 2
    field_simp
  have h3 := h1.trans (he.le.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have h4 := Real.log_le_log hbin' h3
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h4
  push_cast at h4
  exact h4

/-- Upper bound for the hypercontractivity term, under the exact rounded
splitting choice that appears in the manuscript. -/
theorem potts_balance_upper (γ d L x : ℝ) (m : ℕ)
    (hγ : 0 < γ) (hd : 0 < d) (hL : 0 < L)
    (hx : 4 ≤ x) (_hm : (m:ℝ) ≤ x) (hm' : x < (m:ℝ)+1)
    (hmd : (m:ℝ) ≤ d) (hx2 : x^2*L = 2*γ*d) :
    γ*(d-m)*Real.log (((m:ℝ)+1)/(m-1)) ≤ x*L+4*L := by
  have hm2 : (0:ℝ) < (m:ℝ)-1 := by linarith
  have hx0 : 0 < x := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/(m-1) by positivity)
  have hl' : Real.log (((m:ℝ)+1)/(m-1)) ≤ 2/(m-1) := by
    refine hl.trans_eq ?_
    field_simp
    ring
  have haux : x^2 ≤ (x+4)*((m:ℝ)-1) := by
    have h := mul_le_mul_of_nonneg_left (show x-2 ≤ (m:ℝ)-1 by linarith)
      (show 0 ≤ x+4 by linarith)
    nlinarith only [h,hx]
  have hrecip : (1:ℝ)/((m:ℝ)-1) ≤ (x+4)/(x^2) := by
    apply (div_le_div_iff₀ hm2 (sq_pos_of_pos hx0)).mpr
    simpa using haux
  calc
    _ ≤ γ*(d-m)*(2/((m:ℝ)-1)) :=
      mul_le_mul_of_nonneg_left hl' (mul_nonneg hγ.le (sub_nonneg.mpr hmd))
    _ ≤ γ*d*(2/((m:ℝ)-1)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_self d (Nat.cast_nonneg m)) hγ.le) (by positivity)
    _ = (2*γ*d)*(1/((m:ℝ)-1)) := by ring
    _ ≤ (2*γ*d)*((x+4)/(x^2)) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    _ = x*L+4*L := by
      rw [← hx2]
      field_simp

/-- The upper half of (4.22), with an explicit remainder and no
Stirling approximation. Here L = log d. -/
theorem binomial_balance_upper (γ x : ℝ) (d m : ℕ)
    (hγ : 0 < γ) (hd : 2 ≤ d)
    (hx : 4 ≤ x) (hm : (m:ℝ) ≤ x) (hm' : x < (m:ℝ)+1)
    (hmd : m ≤ d) (hx2 : x^2*Real.log d = 2*γ*d) :
    Real.log ((Nat.choose (2*d) (2*m) : ℕ) : ℝ) ≤
      x*Real.log d + x*(Real.log (Real.log d) - Real.log (2*γ) +
        2*Real.log 2 + 2) := by
  have hx0 : 0 < x := by linarith
  have hm0 : (0:ℝ) < m := by linarith
  have hmN : 0 < m := by exact_mod_cast hm0
  have hd0 : (0:ℝ) < d := by positivity
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hmd' : (m:ℝ) ≤ d := by exact_mod_cast hmd
  have hratio : (d:ℝ)/m ≤ 2*d/x := by
    apply (div_le_div_iff₀ hm0 hx0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show x ≤ 2*(m:ℝ) by linarith) hd0.le]
  have hl := Real.log_le_log (by positivity : 0 < (d:ℝ)/m) hratio
  have hnonneg : 0 ≤ Real.log ((d:ℝ)/m) :=
    Real.log_nonneg ((le_div_iff₀ hm0).mpr (by simpa using hmd'))
  have hlogeq : 2*Real.log x + Real.log (Real.log d) =
      Real.log (2*γ) + Real.log d := by
    have h := congrArg Real.log hx2
    rw [Real.log_mul (by positivity) hL.ne', Real.log_pow,
      Real.log_mul (by positivity) hd0.ne'] at h
    push_cast at h
    exact h
  have hlog2 : Real.log (2*d/x) = Real.log 2 + Real.log d - Real.log x := by
    rw [Real.log_div (by positivity) hx0.ne', Real.log_mul (by norm_num) hd0.ne']
  calc
    _ ≤ 2*(m:ℝ)*Real.log ((d:ℝ)/m)+2*(m:ℝ) := choose_log_upper d m hmN hmd
    _ ≤ 2*x*Real.log ((d:ℝ)/m)+2*x := by
      gcongr
    _ ≤ 2*x*Real.log (2*d/x)+2*x := by
      exact add_le_add (mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*x by positivity)) le_rfl
    _ = _ := by
      rw [hlog2]
      nlinarith only [congrArg (fun t : ℝ => x*t) hlogeq]

/-- The exact leading coefficient (2 sqrt(2 gamma)) in the balance. -/
theorem sharp_scale_identity (γ d L x : ℝ)
    (hγ : 0 < γ) (_hd : 0 < d) (hL : 0 < L)
    (hx : 0 < x) (hx2 : x^2*L = 2*γ*d) :
    2*x*L = 2*Real.sqrt (2*γ)*Real.sqrt (d*L) := by
  have h1 : 0 ≤ x*L := by positivity
  have h2 : (x*L)^2 = (2*γ)*(d*L) := by
    calc
      _ = (x^2*L)*L := by ring
      _ = _ := by rw [hx2]; ring
  have h3 := congrArg Real.sqrt h2
  rw [Real.sqrt_sq h1,Real.sqrt_mul (by positivity)] at h3
  nlinarith only [h3]

/-- Proposition 4.3 and coarse exponential control (4.16) imply the
sharp finite upper estimate in Section 5 at the manuscript's prescribed
rounded splitting. The sharp recurrence is an explicit input, not an
axiom, and has not been proved for the Fourier BH constants here. -/
theorem sharp_recurrence_bound (B : ℕ → ℝ) (γ C : ℝ)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hB : ∀ j, 0 < B j)
    (hcoarse : ∀ j : ℕ, 0 < j → Real.log (B j) ≤ C*j)
    (hrec : ∀ d m : ℕ, 2 ≤ m → 2*m ≤ d →
      B d ≤ B m * (((m:ℝ)+1)/(m-1))^(γ*((d:ℝ)-m)) *
        (Nat.choose (2*d) (2*m) : ℝ))
    (d : ℕ) (hd : 2 ≤ d)
    (hx : 4 ≤ Real.sqrt (2*γ*d/Real.log d))
    (hxd : 2*Real.sqrt (2*γ*d/Real.log d) ≤ d) :
    let x := Real.sqrt (2*γ*d/Real.log d)
    Real.log (B d) ≤ 2*Real.sqrt (2*γ)*Real.sqrt (d*Real.log d) +
      4*Real.log d + x*(C + Real.log (Real.log d) - Real.log (2*γ) +
        2*Real.log 2 + 2) := by
  let x := Real.sqrt (2*γ*d/Real.log d)
  let m := ⌊x⌋₊
  change 4 ≤ x at hx
  change 2*x ≤ d at hxd
  have hx0 : 0 < x := by linarith
  have hm : (m:ℝ) ≤ x := Nat.floor_le hx0.le
  have hm' : x < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm2 : (2:ℝ) ≤ m := by linarith
  have hmN : 2 ≤ m := by exact_mod_cast hm2
  have hmd : 2*m ≤ d := by
    exact_mod_cast (show 2*(m:ℝ) ≤ d by linarith)
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hd0 : (0:ℝ) < d := by positivity
  have hx2 : x^2*Real.log d = 2*γ*d := by
    dsimp [x]
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hL.ne']
  have hmM : m ≤ d := by omega
  have hbinpos : (0:ℝ) < Nat.choose (2*d) (2*m) := by
    exact_mod_cast (Nat.choose_pos (show 2*m ≤ 2*d by omega))
  have hm1 : 0 < (m:ℝ)-1 := by linarith
  have hratio : 0 < ((m:ℝ)+1)/(m-1) := by positivity
  have hlog := Real.log_le_log (hB d) (hrec d m hmN hmd)
  rw [Real.log_mul (mul_pos (hB m) (Real.rpow_pos_of_pos hratio _)).ne' hbinpos.ne', Real.log_mul (hB m).ne'
    (Real.rpow_pos_of_pos hratio _).ne', Real.log_rpow hratio] at hlog
  have hco := (hcoarse m (by omega)).trans (mul_le_mul_of_nonneg_left hm hC)
  have hp := potts_balance_upper γ d (Real.log d) x m hγ hd0 hL
    hx hm hm' (by exact_mod_cast hmM) hx2
  have hb := binomial_balance_upper γ x d m hγ hd hx hm hm' hmM hx2
  have hs := sharp_scale_identity γ d (Real.log d) x hγ hd0 hL hx0 hx2
  change Real.log (B d) ≤ _
  linarith only [hlog,hco,hp,hb,hs]

/-- The Potts exponent from (1.22), defined on natural alphabet sizes. -/
noncomputable def gammaPotts (q : ℕ) : ℝ :=
  if q = 2 then 1/2 else (q:ℝ)*Real.log ((q:ℝ)-1)/(4*((q:ℝ)-2))

theorem gammaPotts_pos (q : ℕ) (hq : 2 ≤ q) : 0 < gammaPotts q := by
  unfold gammaPotts
  split
  · norm_num
  · rename_i h
    have hq3 : 3 ≤ q := by omega
    have hq3' : (3:ℝ) ≤ q := by exact_mod_cast hq3
    have hl : 0 < Real.log ((q:ℝ)-1) := Real.log_pos (by linarith)
    have he : 0 < (q:ℝ)-2 := by linarith
    positivity

theorem leading_constant_two :
    2*Real.sqrt (2*gammaPotts 2) = 2 := by
  norm_num [gammaPotts]

theorem leading_constant_general (q : ℕ) (hq : 3 ≤ q) :
    2*Real.sqrt (2*gammaPotts q) =
      Real.sqrt (2*(q:ℝ)*Real.log ((q:ℝ)-1)/((q:ℝ)-2)) := by
  have hγ := gammaPotts_pos q (by omega)
  have hq3' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hqne : q ≠ 2 := by omega
  have hqne' : (q:ℝ)-2 ≠ 0 := by linarith
  calc
    _ = Real.sqrt ((2:ℝ)^2) * Real.sqrt (2*gammaPotts q) := by
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    _ = Real.sqrt ((2:ℝ)^2*(2*gammaPotts q)) := by
      exact (Real.sqrt_mul (sq_nonneg (2:ℝ)) (2*gammaPotts q)).symm
    _ = _ := by
      congr 1
      unfold gammaPotts
      rw [if_neg hqne]
      field_simp
      ring

end CyclicBH
#print axioms CyclicBH.choose_log_upper
#print axioms CyclicBH.potts_balance_upper
#print axioms CyclicBH.binomial_balance_upper
#print axioms CyclicBH.sharp_scale_identity
#print axioms CyclicBH.sharp_recurrence_bound
#print axioms CyclicBH.gammaPotts_pos
#print axioms CyclicBH.leading_constant_two
#print axioms CyclicBH.leading_constant_general
