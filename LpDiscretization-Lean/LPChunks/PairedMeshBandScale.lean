import LPChunks.PairedMeshNormalized

open scoped BigOperators

namespace PTWeightedRecord
open Finset PTGraphs

/-- Section 5, (5.2)--(5.4): substitute the actual tolerance
c*tau*t in the normalized entropy estimate and cancel the mesh
powers against the band energy. -/
theorem paired_mesh_band_scale (a c tau t p C H B F E : ℝ)
    (ha : 0 < a) (hc : 0 < c) (htau : 0 < tau) (ht : 0 < t)
    (hu1 : c*tau*t ≤ 1) (hC : 0 ≤ C) (hH : 1 ≤ H)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hE0 : 0 ≤ E)
    (hE : E ≤ B*F*tau^2*(t^(p/2))^2) :
    Real.sqrt ((32*(4*(⌈1/a⌉₊:ℝ)*C*(1/(c*tau*t)^2)*
      (c*tau*t)^(-a)*(H+(c*tau*t)^(-a))))*E) ≤
      Real.sqrt (256*(⌈1/a⌉₊:ℝ)*C*H*B)*c^(-1-a)*
        tau^(-a)*t^(p/2-1-a)*Real.sqrt F := by
  have hu : 0 < c*tau*t := by positivity
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hmesh : (c*tau*t)^(-a)/(c*tau*t) =
      c^(-1-a)*tau^(-1-a)*t^(-1-a) := by
    calc
      _ = (c*tau*t)^(-a)/(c*tau*t)^(1:ℝ) := by rw [Real.rpow_one]
      _ = (c*tau*t)^(-a-1) := by rw [Real.rpow_sub hu]
      _ = (c*tau*t)^(-1-a) := by congr 1; ring
      _ = _ := by
        rw [Real.mul_rpow (by positivity : 0 ≤ c*tau) ht.le,
          Real.mul_rpow hc.le htau.le]
  have hτ : tau^(-1-a)*tau = tau^(-a) := by
    calc
      _ = tau^(-1-a)*tau^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add htau]; congr 1; ring
  have ht' : t^(-1-a)*t^(p/2) = t^(p/2-1-a) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  let K := 256*(⌈1/a⌉₊:ℝ)*C*H
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKB : 0 ≤ K*B := mul_nonneg hK hB
  have hroot : Real.sqrt (K*E) ≤
      Real.sqrt (K*B)*Real.sqrt F*tau*t^(p/2) := by
    have hpos : 0 ≤ Real.sqrt (K*B)*Real.sqrt F*tau*t^(p/2) := by positivity
    have hsq : K*E ≤ (Real.sqrt (K*B)*Real.sqrt F*tau*t^(p/2))^2 := by
      calc
        _ ≤ K*(B*F*tau^2*(t^(p/2))^2) :=
          mul_le_mul_of_nonneg_left hE hK
        _ = _ := by
          simp only [mul_pow, Real.sq_sqrt hKB, Real.sq_sqrt hF]
          ring
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hpos] at h
  calc
    _ ≤ Real.sqrt (K*E)*((c*tau*t)^(-a)/(c*tau*t)) :=
      paired_mesh_sqrt_normalized a (c*tau*t) C H E ha hu hu1 hC hH hE0
    _ ≤ (Real.sqrt (K*B)*Real.sqrt F*tau*t^(p/2))*
        ((c*tau*t)^(-a)/(c*tau*t)) :=
      mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = _ := by
      rw [hmesh]
      calc
        _ = Real.sqrt (K*B)*c^(-1-a)*(tau^(-1-a)*tau)*
            (t^(-1-a)*t^(p/2))*Real.sqrt F := by ring
        _ = _ := by rw [hτ, ht']

/-- The actual finite profile estimate with the band energy bound
inserted, retaining the residual rather than absorbing it into
the geometric factor. -/
theorem paired_mesh_discrepancy_scaled {T : Type*} [Fintype T]
    (a c tau t p w C H q B F E r R : ℝ)
    (L : Fin ⌈1/a⌉₊ → ℝ) (nu : T → Fin ⌈1/a⌉₊ → ℕ)
    (d b : T → ℝ) (ha : 0 < a) (hc : 0 < c)
    (htau : 0 < tau) (ht : 0 < t) (hu1 : c*tau*t ≤ 1)
    (huw : c*tau*t ≤ w) (hC : 0 ≤ C) (hH : 1 ≤ H)
    (hq : 0 < q) (hq1 : q ≤ 1) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hL : ∀ j, max (L j) (-Real.log q) ≤
      C*((c*tau*t)^(-a))^(j.val+1)*(H+(c*tau*t)^(-a)))
    (hnz : ∀ x, nu x ≠ 0)
    (hK : ∀ j, (∑ x, nu x j) ≤
      ⌈((c*tau*t)^(a*(j.val:ℝ)))^2/(c*tau*t)^2⌉₊ +
      ⌈(w^(a*(j.val:ℝ)))^2/w^2⌉₊)
    (hb : ∀ x, 0 ≤ b x)
    (hd : ∀ x, |d x| ≤ meshThreshold q (layerCost L (nu x))*b x)
    (hE : (∑ x, (b x)^2) ≤ E)
    (hband : E ≤ B*F*tau^2*(t^(p/2))^2) (hr : |r| ≤ R) :
    |(∑ x, d x)+r| ≤ Real.sqrt (256*(⌈1/a⌉₊:ℝ)*C*H*B)*
      c^(-1-a)*tau^(-a)*t^(p/2-1-a)*Real.sqrt F+R := by
  have hu : 0 < c*tau*t := by positivity
  have hE0 : 0 ≤ E :=
    (sum_nonneg (fun x (_ : x ∈ univ) => sq_nonneg (b x))).trans hE
  exact (paired_mesh_discrepancy a (c*tau*t) w C H q E r R L nu d b
    ha hu hu1 huw hC (zero_le_one.trans hH) hq hq1 hL hnz hK hb hd hE hr).trans
    (add_le_add_right (paired_mesh_band_scale a c tau t p C H B F E
      ha hc htau ht hu1 hC hH hB hF hE0 hband) R)

#print axioms paired_mesh_band_scale
#print axioms paired_mesh_discrepancy_scaled

end PTWeightedRecord

