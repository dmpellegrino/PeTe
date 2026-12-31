import RosWeightedGeomTail
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
theorem F_le_cutoff (w : Fin n → ℝ) (d : ℝ) (k : Fin (n+1)) :
    F p w d ≤ (n:ℝ)+costAt p w d k := by
  unfold F
  have hb : BddBelow (Set.range (costAt p w d)) := Set.toFinite (Set.range (costAt p w d)) |>.bddBelow
  exact add_le_add_left (csInf_le hb (Set.mem_range_self k)) _
theorem F_geom_power (hp : 2 < p.toReal) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : Antitone w) (R : ℝ) (hR : 1 ≤ R)
    (hS : (∑ i, (w i)^2) ≤ R) (hn : (n:ℝ) ≤ R^(p.toReal/2)) :
    F p w 1 ≤ (2+(2:ℝ)^(p.toReal/2))*R^(p.toReal^2/(p.toReal+2)) := by
  let r := p.toReal
  let b := 2*r/(r+2)
  let e := r^2/(r+2)
  have hr : 2 < r := hp
  have hR0 : 0 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  have he : 0 ≤ e := div_nonneg (sq_nonneg _) (by linarith)
  have hbe : b*(r/2)=e := by dsimp [b,e]; field_simp [show r+2 ≠ 0 by linarith]; ring
  have hber : b+e=r := by dsimp [b,e]; field_simp [show r+2 ≠ 0 by linarith]; ring
  have heq : r/2 ≤ e := by dsimp [e]; apply (le_div_iff₀ (by linarith : 0 < r+2)).2; nlinarith
  let c := ⌈R^b⌉₊
  let k : Fin (n+1) := ⟨min n c,Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hR1 : 1 ≤ R^b := Real.one_le_rpow hR hb
  have hc0 : 0 ≤ R^b := Real.rpow_nonneg hR0 _
  have hc : R^b ≤ (c:ℝ) := Nat.le_ceil _
  have hkc : (k.val:ℝ) ≤ 2*R^b := by
    have h : (k.val:ℝ) ≤ (c:ℝ) := by exact_mod_cast (min_le_right n c)
    linarith [Nat.ceil_lt_add_one hc0]
  have hhead := Real.rpow_le_rpow (Nat.cast_nonneg k.val) hkc (show 0 ≤ r/2 by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hc0,← Real.rpow_mul hR0,hbe] at hhead
  have htail : (∑ i : Fin n, if k.val ≤ i.val then w i^(2*r/(r-1)) else 0)^(r-1) ≤ R^e := by
    by_cases hnc : n ≤ c
    · have hk : k.val = n := min_eq_left hnc
      have hz : (∑ i : Fin n, if k.val ≤ i.val then w i^(2*r/(r-1)) else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [hk,if_neg (not_le_of_gt i.isLt)]
      rw [hz,Real.zero_rpow (by linarith : r-1 ≠ 0)]
      positivity
    · have hk : k.val = c := min_eq_right (le_of_lt (lt_of_not_ge hnc))
      let j : Fin n := ⟨c,lt_of_not_ge hnc⟩
      have hj : 0 < j.val := by
        have : (0:ℝ) < c := lt_of_lt_of_le (by linarith) hc
        exact_mod_cast this
      have ht := geom_tail_cutoff r hr w hw hm j hj
      have hS0 : 0 ≤ ∑ i, (w i)^2 := sum_nonneg fun _ _ => sq_nonneg _
      have hm1 := Real.rpow_le_rpow hS0 hS (show 0 ≤ r by linarith)
      have hcpos : 0 < (c:ℝ) := by exact_mod_cast hj
      calc
        _ ≤ (∑ i, (w i)^2)^r/(c:ℝ) := by simpa [hk,j,Fin.le_def] using ht
        _ ≤ R^r/(c:ℝ) := div_le_div_of_nonneg_right hm1 hcpos.le
        _ ≤ R^e := by
          apply (div_le_iff₀ hcpos).2
          calc
            R^r = R^e*R^b := by rw [← Real.rpow_add hRpos,add_comm,hber]
            _ ≤ R^e*c := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hR0 _)
  have hN := hn.trans (Real.rpow_le_rpow_of_exponent_le hR heq)
  have h := F_le_cutoff p w 1 k
  unfold costAt at h
  simp only [Real.one_rpow,div_one] at h
  change F p w 1 ≤ (n:ℝ)+((k.val:ℝ)^(r/2)+(∑ i : Fin n, if k.val ≤ i.val then w i^(2*r/(r-1)) else 0)^(r-1)) at h
  change F p w 1 ≤ (2+(2:ℝ)^(r/2))*R^e
  linarith
#print axioms F_le_cutoff
#print axioms F_geom_power
end
end RosWeighted
