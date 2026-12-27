import LPChunks.PairedLayerScales

open scoped BigOperators

namespace PTWeightedRecord
open Finset PTGraphs

/-- The entropy estimate in Section 5, with the logarithmic factor
separated from the mesh power. -/
theorem paired_mesh_entropy_normalized (a u w C H : ℝ)
    (L : Fin ⌈1/a⌉₊ → ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (huw : u ≤ w)
    (hC : 0 ≤ C) (hH : 1 ≤ H) (hL0 : ∀ j, 0 ≤ L j)
    (hL : ∀ j, L j ≤ C*(u^(-a))^(j.val+1)*(H+u^(-a))) :
    let n := ⌈1/a⌉₊
    let N := fun x : ℝ => fun j : Fin n => ⌈(x^(a*(j.val:ℝ)))^2/x^2⌉₊
    (∑ j : Fin n, ((N u j + N w j : ℕ) : ℝ)*L j) ≤
      8*(n:ℝ)*C*H*(u^(-a)/u)^2 := by
  intro n N
  let X := u^(-a)
  have hX : 1 ≤ X := (Real.rpow_zero u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_nonpos.mpr ha.le))
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hHX : H+X ≤ 2*X*H := by
    have h1 : H ≤ X*H := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hX hH0
    have h2 : X ≤ X*H := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH hX0
    linarith only [h1,h2]
  calc
    _ ≤ 4*(n:ℝ)*C*(1/u^2)*X*(H+X) :=
      paired_mesh_entropy a u w C H L ha hu hu1 huw hC hH0 hL0 hL
    _ ≤ 4*(n:ℝ)*C*(1/u^2)*X*(2*X*H) :=
      mul_le_mul_of_nonneg_left hHX (by positivity)
    _ = _ := by
      change 4*(n:ℝ)*C*(1/u^2)*X*(2*X*H) = 8*(n:ℝ)*C*H*(X/u)^2
      ring

/-- Combine the normalized mesh budget with the squared band energy,
before substituting the dyadic height and resolution. -/
theorem paired_mesh_sqrt_normalized (a u C H E : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1)
    (hC : 0 ≤ C) (hH : 1 ≤ H) (hE : 0 ≤ E) :
    Real.sqrt ((32*(4*(⌈1/a⌉₊:ℝ)*C*(1/u^2)*u^(-a)*(H+u^(-a))))*E) ≤
      Real.sqrt (256*(⌈1/a⌉₊:ℝ)*C*H*E)*(u^(-a)/u) := by
  let X := u^(-a)
  have hX : 1 ≤ X := (Real.rpow_zero u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_nonpos.mpr ha.le))
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hHX : H+X ≤ 2*X*H := by
    have h1 : H ≤ X*H := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hX hH0
    have h2 : X ≤ X*H := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH hX0
    linarith only [h1,h2]
  have hfactor : 0 ≤ X/u := div_nonneg hX0 hu.le
  have hbase : 0 ≤ 256*(⌈1/a⌉₊:ℝ)*C*H*E := by positivity
  calc
    _ ≤ Real.sqrt ((256*(⌈1/a⌉₊:ℝ)*C*H*E)*(X/u)^2) := by
      apply Real.sqrt_le_sqrt
      change (32*(4*(⌈1/a⌉₊:ℝ)*C*(1/u^2)*X*(H+X)))*E ≤ _
      calc
        _ ≤ (32*(4*(⌈1/a⌉₊:ℝ)*C*(1/u^2)*X*(2*X*H)))*E :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hHX (by positivity)) (by norm_num)) hE
        _ = _ := by ring
    _ = _ := by rw [Real.sqrt_mul hbase, Real.sqrt_sq hfactor]

#print axioms paired_mesh_entropy_normalized
#print axioms paired_mesh_sqrt_normalized

end PTWeightedRecord

