import RosWeightedSymmetricBasisSections
import RosWeightedSymmetricLower
open scoped ENNReal
namespace RosWeighted
noncomputable section

def symmetricBasisCost (p : ℝ) (n s D : ℝ) : ℝ :=
  n+min (n^(p/2)/D^p) (s^p/(n*D^(2*p)))

theorem symmetricBasisCost_nonneg {p n s D : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s) (hD : 0 ≤ D) :
    0 ≤ symmetricBasisCost p n s D := by
  unfold symmetricBasisCost
  exact add_nonneg hn (le_min
    (div_nonneg (Real.rpow_nonneg hn _) (Real.rpow_nonneg hD _))
    (div_nonneg (Real.rpow_nonneg hs _) (mul_nonneg hn (Real.rpow_nonneg hD _))))

theorem symmetricBasisCost_compare {p n s t D B : ℝ}
    (hp : 0 < p) (hn : 0 ≤ n) (hs : 0 ≤ s) (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hB : 1 ≤ B) (hst : s ≤ B*t) :
    symmetricBasisCost p n s D ≤ B^p*symmetricBasisCost p n t D := by
  let A := n^(p/2)/D^p
  let C := n*D^(2*p)
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg hn _) (Real.rpow_nonneg hD _)
  have hC : 0 ≤ C := mul_nonneg hn (Real.rpow_nonneg hD _)
  have hBp : 1 ≤ B^p := Real.one_le_rpow hB hp.le
  have hBp0 : 0 ≤ B^p := by linarith
  have hst' := Real.rpow_le_rpow hs hst hp.le
  rw [Real.mul_rpow (by linarith : 0 ≤ B) ht] at hst'
  have htail : s^p/C ≤ B^p*(t^p/C) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hst' hC
  change n+min A (s^p/C) ≤ B^p*(n+min A (t^p/C))
  rw [mul_add]
  have hm : min A (s^p/C) ≤ B^p*min A (t^p/C) := by
    rcases le_total A (t^p/C) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left hA hBp)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans htail
  nlinarith [mul_le_mul_of_nonneg_right hBp hn]

theorem symmetricBasisCost_model (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (n : ℕ) (hn : 0 < n) (w d : ℝ) (hw : 0 ≤ w) (hd : 0 < d) :
    F p (fun _ : Fin n => w) d ≤ symmetricBasisCost p.toReal n ((n:ℝ)*w^2) d ∧
    symmetricBasisCost p.toReal n ((n:ℝ)*w^2) d ≤ (2:ℝ)^(p.toReal-1)*F p (fun _ : Fin n => w) d := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have he : (((n:ℝ)*w^2)^p.toReal)/(n*d^(2*p.toReal)) =
      (n:ℝ)^(p.toReal-1)*w^(2*p.toReal)/d^(2*p.toReal) := by
    rw [Real.mul_rpow hn0.le (sq_nonneg w),← Real.rpow_two,← Real.rpow_mul hw,
      Real.rpow_sub hn0,Real.rpow_one]
    field_simp [hn0.ne',(Real.rpow_pos_of_pos hd _).ne']
  unfold symmetricBasisCost
  rw [he]
  exact ⟨symmetric_F_upper p hp w d hw,symmetric_F_lower p hp w d hw hd⟩

theorem symmetricBasisCost_comparison (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (n k : ℕ) (hn : 0 < n) (w d a b : ℝ) (hw : 0 ≤ w) (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b) (hklo : a*((n:ℝ)*w^2) ≤ k) (hkhi : (k:ℝ) ≤ b*((n:ℝ)*w^2)) :
    F p (fun _ : Fin n => w) d ≤ (max 1 a⁻¹)^p.toReal*symmetricBasisCost p.toReal n k d ∧
    symmetricBasisCost p.toReal n k d ≤
      ((max 1 b)^p.toReal*(2:ℝ)^(p.toReal-1))*F p (fun _ : Fin n => w) d := by
  have hr : 0 < p.toReal := by linarith
  have hs : 0 ≤ (n:ℝ)*w^2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg w)
  have hmodel := symmetricBasisCost_model p hp n hn w d hw hd
  have hA : (n:ℝ)*w^2 ≤ max 1 a⁻¹*(k:ℝ) := by
    calc
      _ ≤ a⁻¹*(k:ℝ) := by
        rw [le_inv_mul_iff₀ ha]
        simpa [mul_comm] using hklo
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)
  have hB : (k:ℝ) ≤ max 1 b*((n:ℝ)*w^2) := hkhi.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
  constructor
  · exact hmodel.1.trans (symmetricBasisCost_compare hr (Nat.cast_nonneg _) hs (Nat.cast_nonneg _) hd.le
      (le_max_left _ _) hA)
  · exact (symmetricBasisCost_compare hr (Nat.cast_nonneg n) (Nat.cast_nonneg k) hs hd.le
      (le_max_left _ _) hB).trans
      ((mul_le_mul_of_nonneg_left hmodel.2 (Real.rpow_nonneg (by positivity) _)).trans_eq (by ring))

#print axioms symmetricBasisCost_compare
#print axioms symmetricBasisCost_model
#print axioms symmetricBasisCost_comparison
end
end RosWeighted
