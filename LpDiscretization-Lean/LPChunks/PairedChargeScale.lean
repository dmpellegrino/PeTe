import LPChunks.PairedRealizedDiscrepancy
import LPChunks.PairedMeshBandScale

open scoped BigOperators

namespace PTPairedGrid
open Finset

set_option maxHeartbeats 400000

/-- The discarded fraction contributes only logarithmic charges in the
two grid indices, with no dependence on the size of the grid. -/
theorem pgm_grid_discard_log {l v : ℕ} (n : ℕ) (hn : 0 < n)
    (b : Fin l × Fin v) :
    -Real.log (pgm_gridDiscard n b) =
      Real.log (512*(n:ℝ)) + 2*Real.log ((b.1.val:ℝ)+1) +
        2*Real.log ((b.2.val:ℝ)+1) := by
  let A : ℝ := 512*(n:ℝ)
  let B : ℝ := (b.1.val:ℝ)+1
  let C : ℝ := (b.2.val:ℝ)+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  change -Real.log (1/A*(1/B^2)*(1/C^2)) =
    Real.log A+2*Real.log B+2*Real.log C
  rw [Real.log_mul (by positivity : 1/A*(1/B^2) ≠ 0)
      (by positivity : 1/C^2 ≠ 0),
    Real.log_mul (by positivity : 1/A ≠ 0) (by positivity : 1/B^2 ≠ 0),
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) hA.ne',
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (pow_ne_zero 2 hB.ne'),
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (pow_ne_zero 2 hC.ne')]
  simp only [Real.log_one, Real.log_pow]
  ring

/-- The extra parent/address charge of the paired decoder is bounded
by the logarithms of its two integer caps. -/
theorem pgm_merge_log_bound (K D : ℕ) :
    Real.log (2*(1+(K:ℝ)*((D:ℝ)+1))) ≤
      Real.log 2+Real.log ((K:ℝ)+1)+Real.log ((D:ℝ)+1) := by
  have hk : 0 ≤ (K:ℝ) := Nat.cast_nonneg K
  have hd : 0 ≤ (D:ℝ) := Nat.cast_nonneg D
  calc
    _ ≤ Real.log (2*(((K:ℝ)+1)*((D:ℝ)+1))) := by
      apply Real.log_le_log (by positivity)
      nlinarith only [hd]
    _ = _ := by
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
        (by positivity : ((K:ℝ)+1)*((D:ℝ)+1) ≠ 0),
        Real.log_mul (by positivity : (K:ℝ)+1 ≠ 0)
          (by positivity : (D:ℝ)+1 ≠ 0)]
      ring

theorem pgm_pair_charge_upper {n : ℕ}
    (X Y : Fin n → ℝ) (K D : ℕ) (q B : ℝ) (j : Fin n)
    (hB : 0 ≤ B) (hX : X j ≤ B) (hY : Y j ≤ B)
    (hmerge : Real.log 2+Real.log ((K:ℝ)+1)+Real.log ((D:ℝ)+1) ≤ B)
    (hq : -Real.log q ≤ B) :
    pgm_pairCharge X Y K D q j ≤ 2*B := by
  unfold pgm_pairCharge pgm_pairBase
  apply max_le
  · exact mul_le_mul_of_nonneg_left
      (max_le (max_le hX hY) ((pgm_merge_log_bound K D).trans hmerge)) (by norm_num)
  · linarith only [hq,hB]

/-- Equation (5.3), for the actual charge used by the certified
simultaneous coloring. The two input dictionary weights and the
additional merge and discard logarithms are majorized separately. -/
theorem pgm_mesh_charge_entropy (a u w C H q : ℝ)
    (X Y : Fin ⌈1/a⌉₊ → ℝ) (K D : ℕ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (huw : u ≤ w)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hX : ∀ j, X j ≤ C*(u^(-a))^(j.val+1)*(H+u^(-a)))
    (hY : ∀ j, Y j ≤ C*(u^(-a))^(j.val+1)*(H+u^(-a)))
    (hmerge : ∀ j : Fin ⌈1/a⌉₊,
      Real.log 2+Real.log ((K:ℝ)+1)+Real.log ((D:ℝ)+1) ≤
        C*(u^(-a))^(j.val+1)*(H+u^(-a)))
    (hq : ∀ j : Fin ⌈1/a⌉₊, -Real.log q ≤
      C*(u^(-a))^(j.val+1)*(H+u^(-a))) :
    let N := fun x : ℝ => fun j : Fin ⌈1/a⌉₊ => ⌈(x^(a*(j.val:ℝ)))^2/x^2⌉₊
    (∑ j : Fin ⌈1/a⌉₊, ((N u j+N w j : ℕ):ℝ)*pgm_pairCharge X Y K D q j) ≤
      4*(⌈1/a⌉₊:ℝ)*(2*C)*(1/u^2)*u^(-a)*(H+u^(-a)) := by
  intro N
  let L := pgm_pairCharge X Y K D q
  have hL0 : ∀ j, 0 ≤ L j := pgm_pair_charge_nonneg X Y K D q
  have hL (j : Fin ⌈1/a⌉₊) : L j ≤ (2*C)*(u^(-a))^(j.val+1)*(H+u^(-a)) := by
    calc
      _ ≤ 2*(C*(u^(-a))^(j.val+1)*(H+u^(-a))) :=
        pgm_pair_charge_upper X Y K D q _ j (by positivity)
          (hX j) (hY j) (hmerge j) (hq j)
      _ = _ := by ring
  exact PTWeightedRecord.paired_mesh_entropy a u w (2*C) H L
    ha hu hu1 huw (by positivity) hH hL0 hL

/-- Substitute (5.3) and the localized energy (5.2) into the exact
realized discrepancy bound. This yields the scale of (5.4). -/
theorem pgm_scaled_cell_discrepancy
    (a c tau t p w C H q B F E d : ℝ)
    (X Y : Fin ⌈1/a⌉₊ → ℝ) (K D : ℕ)
    (ha : 0 < a) (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t)
    (hu1 : c*tau*t ≤ 1) (huw : c*tau*t ≤ w)
    (hC : 0 ≤ C) (hH : 1 ≤ H) (hB : 0 ≤ B) (hF : 0 ≤ F) (hE0 : 0 ≤ E)
    (hX : ∀ j, X j ≤ C*((c*tau*t)^(-a))^(j.val+1)*(H+(c*tau*t)^(-a)))
    (hY : ∀ j, Y j ≤ C*((c*tau*t)^(-a))^(j.val+1)*(H+(c*tau*t)^(-a)))
    (hmerge : ∀ j : Fin ⌈1/a⌉₊,
      Real.log 2+Real.log ((K:ℝ)+1)+Real.log ((D:ℝ)+1) ≤
        C*((c*tau*t)^(-a))^(j.val+1)*(H+(c*tau*t)^(-a)))
    (hq : ∀ j : Fin ⌈1/a⌉₊, -Real.log q ≤
      C*((c*tau*t)^(-a))^(j.val+1)*(H+(c*tau*t)^(-a)))
    (hE : E ≤ B*F*tau^2*(t^(p/2))^2)
    (hd : |d| ≤ Real.sqrt ((32*∑ j : Fin ⌈1/a⌉₊,
      ((⌈((c*tau*t)^(a*(j.val:ℝ)))^2/(c*tau*t)^2⌉₊+
        ⌈(w^(a*(j.val:ℝ)))^2/w^2⌉₊ : ℕ):ℝ)*pgm_pairCharge X Y K D q j)*E)) :
    |d| ≤ Real.sqrt (256*(⌈1/a⌉₊:ℝ)*(2*C)*H*B)*c^(-1-a)*
      tau^(-a)*t^(p/2-1-a)*Real.sqrt F := by
  have hu : 0 < c*tau*t := by positivity
  have hb := pgm_mesh_charge_entropy a (c*tau*t) w C H q X Y K D
    ha hu hu1 huw hC (zero_le_one.trans hH) hX hY hmerge hq
  have hscaled := PTWeightedRecord.paired_mesh_band_scale a c tau t p (2*C) H B F E
    ha hc htau ht hu1 (mul_nonneg (by norm_num) hC) hH hB hF hE0 hE
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 32)) hE0
  exact hd.trans ((Real.sqrt_le_sqrt hprod).trans hscaled)

#print axioms pgm_grid_discard_log
#print axioms pgm_merge_log_bound
#print axioms pgm_pair_charge_upper
#print axioms pgm_mesh_charge_entropy
#print axioms pgm_scaled_cell_discrepancy

end PTPairedGrid

