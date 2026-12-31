import RosWeightedLower
import RosReverse
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Restrict a complex embedding to real vectors and split real/imaginary
output coordinates; the distortion increases by at most two. -/
theorem fits_real_of_complex (hp : 2 < p.toReal) (w : Fin n → ℝ) {D : ℝ}
    (hD : 1 ≤ D) (h : Fits p (K:=ℂ) w D N) :
    Fits p (K:=ℝ) w (2*D) (N+N) := by
  obtain ⟨a,ha,T,hT⟩ := h
  have hex (x : Fin n → ℝ) : X p w (RosReverse.embed x) = X p w x := by
    unfold X
    rw [RosReverse.lp_embed p (by linarith)]
    congr 2
    apply sum_congr rfl
    intro i _
    simp [RosReverse.embed]
  have hf : (1/2:ℝ) ≤ (2:ℝ)^(-(1/2-1/p.toReal)) := by
    have h0 : 0 < p.toReal := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (-1:ℝ) ≤ -(1/2-1/p.toReal) by
        have := one_div_nonneg.mpr h0.le
        linarith)
    norm_num at h ⊢
    exact h
  refine ⟨a/2, by positivity, RosReverse.restrictSplit T, ?_⟩
  intro x
  obtain ⟨hl,hu⟩ := RosReverse.split_bounds p hp.le (T (RosReverse.embed x))
  have hh := hT (RosReverse.embed x)
  rw [hex x] at hh
  have hX : 0 ≤ X p w x := (norm_nonneg _).trans (le_max_left _ _)
  constructor
  · change a/2 * X p w x ≤ RosComplex.lp p (RosReverse.splitRI (T (RosReverse.embed x)))
    calc
      _ = (1/2:ℝ)*(a*X p w x) := by ring
      _ ≤ (2:ℝ)^(-(1/2-1/p.toReal))*(a*X p w x) :=
        mul_le_mul_of_nonneg_right hf (mul_nonneg ha.le hX)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh.1 (Real.rpow_nonneg (by norm_num) _)).trans hl
  · change RosComplex.lp p (RosReverse.splitRI (T (RosReverse.embed x))) ≤ _
    apply (hu.trans hh.2).trans
    ring_nf
    exact le_rfl

/-- The comparison of F at D and 2D follows directly from the cutoff costs. -/
theorem F_double (hp : 2 < p.toReal) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    {D : ℝ} (hD : 0 < D) :
    F p w D ≤ (2:ℝ)^(2*p.toReal)*F p w (2*D) := by
  let C : ℝ := (2:ℝ)^(2*p.toReal)
  have hp0 : 0 < p.toReal := by linarith
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  have hc1 : 1 ≤ C := Real.one_le_rpow (by norm_num) (by positivity)
  have hcost (j : Fin (n+1)) : costAt p w D j ≤ C*costAt p w (2*D) j := by
    let A : ℝ := (j.val:ℝ)^(p.toReal/2)
    let B : ℝ := (∑ i : Fin n, if j.val ≤ i.val then w i^(2*p.toReal/(p.toReal-1)) else 0)^(p.toReal-1)
    have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hB : 0 ≤ B := by unfold B; exact Real.rpow_nonneg (sum_nonneg fun i _ => by split <;> first | exact Real.rpow_nonneg (hw i) _ | exact le_rfl) _
    change A/D^p.toReal+B/D^(2*p.toReal) ≤ C*(A/(2*D)^p.toReal+B/(2*D)^(2*p.toReal))
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hD.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hD.le, mul_add]
    have h2 : 0 < (2:ℝ)^p.toReal := Real.rpow_pos_of_pos (by norm_num) _
    have hD1 : 0 < D^p.toReal := Real.rpow_pos_of_pos hD _
    have hD2 : 0 < D^(2*p.toReal) := Real.rpow_pos_of_pos hD _
    have hc2 : (2:ℝ)^p.toReal ≤ C := by
      unfold C
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have ha : A/D^p.toReal ≤ C*(A/((2:ℝ)^p.toReal*D^p.toReal)) := by
      rw [← mul_div_assoc]
      calc
        _ = ((2:ℝ)^p.toReal*A)/((2:ℝ)^p.toReal*D^p.toReal) := by
          field_simp [h2.ne', hD1.ne']
          <;> ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hA) (mul_nonneg h2.le hD1.le)
    have hb : B/D^(2*p.toReal) = C*(B/(C*D^(2*p.toReal))) := by
      field_simp [hC.ne', hD2.ne'] <;> ring
    exact add_le_add ha (le_of_eq hb)
  have hnonneg (t : ℝ) (ht : 0 < t) (j : Fin (n+1)) : 0 ≤ costAt p w t j := by
    unfold costAt
    have hs : 0 ≤ ∑ i : Fin n, if j.val ≤ i.val then w i^(2*p.toReal/(p.toReal-1)) else 0 := by
      apply sum_nonneg
      intro i _
      split
      · exact Real.rpow_nonneg (hw i) _
      · exact le_rfl
    exact add_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg ht.le _))
      (div_nonneg (Real.rpow_nonneg hs _) (Real.rpow_nonneg ht.le _))
  have hbdd : BddBelow (Set.range (costAt p w D)) := ⟨0, by rintro _ ⟨j,rfl⟩; exact hnonneg D hD j⟩
  have hmin : sInf (Set.range (costAt p w D))/C ≤ sInf (Set.range (costAt p w (2*D))) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    apply (div_le_iff₀ hC).2
    rw [mul_comm]
    exact (csInf_le hbdd (Set.mem_range_self j)).trans (hcost j)
  have hm := (div_le_iff₀ hC).mp hmin
  unfold F
  change (n:ℝ)+sInf (Set.range (costAt p w D)) ≤ C*((n:ℝ)+sInf (Set.range (costAt p w (2*D))))
  rw [mul_add, mul_comm C (sInf _)]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg n)) hm

/-- The lower bound is uniform over both scalar fields. -/
theorem theoremA_lower_X (hp : 2 < p.toReal) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n N : ℕ) (w : Fin n → ℝ) (D : ℝ),
      0 < n → 1 ≤ D → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
      (Fits p (K:=ℝ) w D N ∨ Fits p (K:=ℂ) w D N) →
        F p w D ≤ K*(N:ℝ) := by
  obtain ⟨K,hK,hl⟩ := theoremA_lower_real p hp
  let C : ℝ := (2:ℝ)^(2*p.toReal)
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  have hC1 : 1 ≤ C := Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨2*C*K, by positivity, ?_⟩
  intro n N w D hn hD hw hw' hm hf
  rcases hf with hr | hc
  · apply (hl n N w D hn hD hw hw' hm hr).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
    nlinarith
  · have hreal := fits_real_of_complex p hp w hD hc
    have h := hl n (N+N) w (2*D) hn (by linarith) hw hw' hm hreal
    have hh := F_double p hp w hw (show 0 < D by linarith)
    change F p w D ≤ C*F p w (2*D) at hh
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left h hC.le).trans
    push_cast
    ring_nf
    exact le_rfl

#print axioms theoremA_lower_X
#print axioms fits_real_of_complex
#print axioms F_double
end
end RosWeighted
