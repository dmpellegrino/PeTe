import RosWeightedAggregate
import RosWeightedSignSum
import RosWeightedCutoff
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

/-- Taking the 2/p power of the combined row and random sign estimate. -/
theorem master_numeric {p L Z N H D B : ℝ} (hp : 2 < p)
    (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (hD : 0 < D) (hB : 0 < B)
    (h : L^(p/2) / D^p ≤ B*(N^(1/2:ℝ)*Z^(1/2:ℝ)+N*H^(p/2))) :
    L ≤ B^(2/p)*D^2*(N^(1/p)*Z^(1/p)+N^(2/p)*H) := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 2/p := by positivity
  have hq : p/2*(2/p) = 1 := by field_simp
  have hDpow : 0 < D^p := Real.rpow_pos_of_pos hD _
  have h' := (div_le_iff₀ hDpow).mp h
  have h'' := Real.rpow_le_rpow (Real.rpow_nonneg hL _) h' hr.le
  rw [← Real.rpow_mul hL, hq, Real.rpow_one] at h''
  let a := N^(1/2:ℝ)*Z^(1/2:ℝ)
  let b := N*H^(p/2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  change L ≤ (B*(a+b)*D^p)^(2/p) at h''
  rw [Real.mul_rpow (mul_nonneg hB.le (add_nonneg ha hb)) hDpow.le,
    Real.mul_rpow hB.le (add_nonneg ha hb), ← Real.rpow_mul hD.le,
    show p*(2/p) = 2 by field_simp, Real.rpow_two] at h''
  have hab := Real.rpow_add_le_add_rpow ha hb hr.le (by
    apply (div_le_iff₀ hp0).2
    linarith)
  have hfinal := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hB.le (2/p))) (sq_nonneg D)
  have hh : L ≤ B^(2/p)*(a^(2/p)+b^(2/p))*D^2 := h''.trans hfinal
  have ea : a^(2/p) = N^(1/p)*Z^(1/p) := by
    unfold a
    rw [Real.mul_rpow (Real.rpow_nonneg hN _) (Real.rpow_nonneg hZ _),
      ← Real.rpow_mul hN, ← Real.rpow_mul hZ,
      show (1/2:ℝ)*(2/p) = 1/p by ring]
  have eb : b^(2/p) = N^(2/p)*H := by
    unfold b
    rw [Real.mul_rpow hN (Real.rpow_nonneg hH _), ← Real.rpow_mul hH, hq, Real.rpow_one]
  rw [ea, eb] at hh
  convert hh using 1 <;> ring

variable {n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Equation (2.1) in the revised manuscript, for real matrices.
The constant is uniform in n, N, D, weights and test vectors. -/
theorem master (hp : 2 < p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n N : ℕ) (w z : Fin n → ℝ)
    (D H : ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → (∀ i, 0 ≤ z i) →
    0 < D → 0 ≤ H → (∀ i, w i^2*z i ≤ H) →
    ∀ (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ)),
      (∀ x, X p w x / D ≤ RosComplex.lp p (T x)) →
      (∀ x, RosComplex.lp p (T x) ≤ X p w x) →
      ∑ i, w i^2*z i ≤ C*D^2*((N:ℝ)^(1/p.toReal)*(∑ i, z i^p.toReal)^(1/p.toReal)
        +(N:ℝ)^(2/p.toReal)*H) := by
  have hp0 : 0 < p.toReal := by linarith
  obtain ⟨B,hB,hkh⟩ := weighted_khintchine p hp0
  refine ⟨B^(2/p.toReal), Real.rpow_pos_of_pos hB _, ?_⟩
  intro n N w z D H hw hw' hz hD hH hwz T hTl hTu
  have hs := sign_sum p hp w z hz hD T hTl (fun a => hkh n a z hz)
  have hr := weighted_rows p hp w z hw hw' hz hH hwz T hTu
  have h := hs.trans (mul_le_mul_of_nonneg_left hr hB.le)
  rw [Real.sqrt_eq_rpow] at h
  exact master_numeric hp (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hz i))
    (sum_nonneg fun i _ => Real.rpow_nonneg (hz i) _) (Nat.cast_nonneg _) hH hD hB h

#print axioms master_numeric
#print axioms master
end
end RosWeighted
