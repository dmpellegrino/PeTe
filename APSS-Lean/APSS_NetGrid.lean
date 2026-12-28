module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section
open scoped BigOperators

namespace APSS

/-- Rounding a real coordinate towards zero to a lattice of mesh 1/D. -/
theorem exists_round_towards_zero (D : ℝ) (hD : 0 < D) (x : ℝ) :
    ∃ k : ℤ, |(k : ℝ)/D| ≤ |x| ∧ |x-(k : ℝ)/D| ≤ 1/D := by
  have hnonneg (u : ℝ) (hu : 0 ≤ u) :
      ∃ k : ℤ, 0 ≤ (k : ℝ)/D ∧ (k : ℝ)/D ≤ u ∧
        u-(k : ℝ)/D ≤ 1/D := by
    let k : ℤ := ⌊D*u⌋
    have hk : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg hD.le hu)
    have hku : (k : ℝ) ≤ D*u := Int.floor_le _
    have huk : D*u < (k : ℝ)+1 := Int.lt_floor_add_one _
    have hku' : (k : ℝ)/D ≤ u := (div_le_iff₀ hD).mpr (by linarith)
    refine ⟨k, div_nonneg (by exact_mod_cast hk) hD.le, hku', ?_⟩
    apply (le_div_iff₀ hD).mpr
    rw [sub_mul, div_mul_cancel₀ _ hD.ne']
    linarith
  by_cases hx : 0 ≤ x
  · obtain ⟨k, hk, hku, hdiff⟩ := hnonneg x hx
    exact ⟨k, by simpa [abs_of_nonneg hk, abs_of_nonneg hx] using hku,
      by simpa [abs_of_nonneg (sub_nonneg.mpr hku)] using hdiff⟩
  · have hx' : 0 ≤ -x := by linarith
    obtain ⟨k, hk, hku, hdiff⟩ := hnonneg (-x) hx'
    refine ⟨-k, ?_, ?_⟩
    · rw [Int.cast_neg, neg_div, abs_neg, abs_of_nonneg hk, ← abs_neg x, abs_of_nonneg hx']
      exact hku
    · rw [Int.cast_neg, neg_div, sub_neg_eq_add]
      have he : x+(k : ℝ)/D = -(-x-(k : ℝ)/D) := by ring
      rw [he, abs_neg, abs_of_nonneg (sub_nonneg.mpr hku)]
      exact hdiff

/-- The rounding required in the V68 grid proof, expressed using real power sums:
both the rounded vector and twice the error are in the original unit ball. -/
theorem exists_lp_half_grid {d N : ℕ} (hdN : d ≤ N) (hN : 0 < N)
    (p : ℝ) (hp : 1 ≤ p) (x : Fin d → ℝ) (hx : ∑ j, |x j|^p ≤ 1) :
    ∃ k : Fin d → ℤ,
      (∀ j, |(k j : ℝ)| ≤ 2*(N : ℝ)) ∧
      (∑ j, |(k j : ℝ)/(2*(N : ℝ))|^p) ≤ 1 ∧
      (∑ j, |2*(x j-(k j : ℝ)/(2*(N : ℝ)))|^p) ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let D : ℝ := 2*(N : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  choose k hk hkdiff using fun j => exists_round_towards_zero D hD (x j)
  have hx' (j : Fin d) : |x j| ≤ 1 := by
    have hj : |x j|^p ≤ 1 := le_trans
      (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (abs_nonneg (x i)) p)
        (Finset.mem_univ j)) hx
    by_contra! h
    have hp' : 0 < p := by linarith
    have hcontra := Real.rpow_lt_rpow (by norm_num : 0 ≤ (1 : ℝ)) h hp'
    rw [Real.one_rpow] at hcontra
    linarith
  refine ⟨k, ?_, ?_, ?_⟩
  · intro j
    have hj := le_trans (hk j) (hx' j)
    rw [abs_div, abs_of_pos hD] at hj
    exact (div_le_iff₀ hD).mp hj |>.trans (by simp [D])
  · change (∑ j, |(k j : ℝ)/D|^p) ≤ 1
    exact (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (hk i)
      (by linarith)).trans hx
  · change (∑ j, |2*(x j-(k j : ℝ)/D)|^p) ≤ 1
    have hNu : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hInv : 0 ≤ 1/(N : ℝ) := by positivity
    have hInv' : 1/(N : ℝ) ≤ 1 := (div_le_iff₀ hN').2 (by simpa using hNu)
    have hcoord (i : Fin d) : |2*(x i-(k i : ℝ)/D)| ≤ 1/(N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2*(1/D) := by gcongr; exact hkdiff i
        _ = 1/(N : ℝ) := by dsimp [D]; field_simp
    calc
      _ ≤ ∑ _j : Fin d, (1/(N : ℝ))^p :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (hcoord i)
          (by linarith)
      _ ≤ ∑ _j : Fin d, 1/(N : ℝ) :=
        Finset.sum_le_sum fun _ _ => Real.rpow_le_self_of_le_one hInv hInv' hp
      _ ≤ 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_one_div]
        exact (div_le_iff₀ hN').mpr (by simpa using (Nat.cast_le.mpr hdN : (d:ℝ) ≤ N))

end APSS

#print axioms APSS.exists_round_towards_zero
#print axioms APSS.exists_lp_half_grid
