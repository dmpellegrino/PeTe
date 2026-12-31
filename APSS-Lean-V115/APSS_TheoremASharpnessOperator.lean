import APSS_MatrixCenterBound
import Mathlib.Tactic
open scoped BigOperators
namespace APSS
noncomputable section

theorem sharp_operator_test {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (V : Fin m → Fin n → ℝ) (x : MatrixTestBall n p) :
    (∑ i, |∑ j, V i j*x.val j|^q)^(1/q) ≤ matrixOperator p q V := by
  have H := le_csSup (matrixPowerSup_bdd hp hq.le V) (Set.mem_range_self
    (f := fun x : MatrixTestBall n p => ∑ i, matrixRowPower q (V i) x.val) x)
  exact Real.rpow_le_rpow (by positivity) H (by positivity)

theorem sharp_operator_entry {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (V : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    |V i j| ≤ matrixOperator p q V := by
  let x : MatrixTestBall n p := ⟨fun k => if k=j then 1 else 0, by
    calc
      _ = ∑ k : Fin n, if k=j then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k=j <;> simp [h, Real.zero_rpow hp.ne']
      _ = 1 := by simp
      _ ≤ 1 := le_rfl⟩
  have H := sharp_operator_test hp hq V x
  have He (l : Fin m) : ∑ k, V l k*x.val k = V l j := by
    dsimp [x]
    simp [mul_ite]
  simp_rw [He] at H
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (V i j)) q)
    (Finset.single_le_sum (f := fun l : Fin m => |V l j|^q)
      (fun l _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)) (by positivity : 0 ≤ 1/q)
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne',Real.rpow_one] at H'
  exact H'.trans H

theorem sharp_operator_rows {m n : ℕ} {p q a : ℝ}
    (hp : 0 < p) (hq : 1 ≤ q) (hn : 0 < n) (ha : 0 ≤ a)
    (V : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (h : ∀ i ∈ S, a ≤ |∑ j, V i j|) :
    (S.card:ℝ)*(a*(n:ℝ)^(-1/p)) ≤ (m:ℝ)^(1-1/q)*matrixOperator p q V := by
  let c : ℝ := (n:ℝ)^(-1/p)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  let x : MatrixTestBall n p := ⟨fun _ => c, by
    simp only [abs_of_nonneg hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [c]
    rw [← Real.rpow_mul hn0.le, show -1/p*p = -1 by field_simp,
      Real.rpow_neg_one]
    exact (mul_inv_cancel₀ hn0.ne').le⟩
  have H := sharp_operator_test hp (by linarith : 0 < q) V x
  have Hr (i : Fin m) : |∑ j, V i j*x.val j| = |∑ j, V i j| * c := by
    change |∑ j, V i j*c| = _
    rw [← Finset.sum_mul,abs_mul,abs_of_nonneg hc]
  have hsum : (S.card:ℝ)*(a*c) ≤ ∑ i, |∑ j, V i j*x.val j| := by
    calc
      _ = ∑ _i ∈ S, a*c := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, |∑ j, V i j*x.val j| := Finset.sum_le_sum fun i hi => by
        rw [Hr]; exact mul_le_mul_of_nonneg_right (h i hi) hc
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => abs_nonneg _)
  by_cases hq1 : q=1
  · subst q
    simp at H ⊢
    exact hsum.trans H
  · have hq' : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
    have hθ : 0 < 1/q := by positivity
    have hη : 0 < 1-1/q := sub_pos.mpr ((div_lt_one (by linarith : 0 < q)).mpr hq')
    have HH := Real.inner_le_Lp_mul_Lq_of_nonneg
      (f := fun i : Fin m => |∑ j, V i j*x.val j|) (g := fun _ : Fin m => 1)
      Finset.univ (Real.holderConjugate_one_div hθ hη (by ring))
      (fun i _ => abs_nonneg _) (fun i _ => zero_le_one)
    simp only [one_div_div,div_one,mul_one,Real.one_rpow,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at HH
    have H' := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (Nat.cast_nonneg m) (1-1/q))
    exact hsum.trans (HH.trans (H'.trans_eq (mul_comm _ _)))

#print axioms sharp_operator_test
#print axioms sharp_operator_entry
#print axioms sharp_operator_rows
end
end APSS
