import LPChunks.ProfileMeshBudget

open scoped BigOperators

namespace PTWeightedRecord
open Finset PTGraphs

/-- For every active layer, the rounded length at a coarser tolerance
is bounded in terms of the finer tolerance alone. -/
theorem mesh_layer_length (a u w : ℝ) (t : ℕ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (huw : u ≤ w)
    (ht : t < ⌈1/a⌉₊) :
    (⌈(w^(a*(t:ℝ)))^2/w^2⌉₊ : ℝ) ≤ 2*(1/u^2)/(u^(-a))^(2*t) := by
  have hw := hu.trans_le huw
  have ht' : (t:ℝ) < 1/a := Nat.lt_ceil.mp ht
  have hta := (lt_div_iff₀ ha).mp ht'
  have he : a*(t:ℝ) ≤ 1 := by linarith only [hta]
  have hs : u ≤ u^(a*(t:ℝ)) := (Real.rpow_one u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 he)
  have hq : 1 ≤ (u^(a*(t:ℝ)))^2/u^2 :=
    (one_le_div (pow_pos hu 2)).mpr (pow_le_pow_left₀ hu.le hs 2)
  have hident (x : ℝ) (hx : 0 < x) :
      (x^(a*(t:ℝ)))^2/x^2 = (1/x^(1-a*(t:ℝ)))^2 := by
    rw [Real.rpow_sub hx, Real.rpow_one, one_div, inv_div, div_pow]
  have hmono : (w^(a*(t:ℝ)))^2/w^2 ≤ (u^(a*(t:ℝ)))^2/u^2 := by
    rw [hident w hw, hident u hu]
    exact pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow hu.le huw (sub_nonneg.mpr he))) 2
  calc
    _ ≤ (w^(a*(t:ℝ)))^2/w^2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (w^(a*(t:ℝ)))^2/w^2)).le
    _ ≤ 2*((u^(a*(t:ℝ)))^2/u^2) := by linarith only [hq,hmono]
    _ = _ := by
      rw [Real.rpow_mul_natCast hu.le, Real.rpow_neg hu.le, inv_pow,
        div_inv_eq_mul, Nat.mul_comm 2 t, pow_mul]
      ring

/-- The projection count J is rounded upwards only once. -/
theorem mesh_degree_multiplier (X p : ℝ) (n j : ℕ)
    (hX : 1 ≤ X) (hp : 0 ≤ p) (hj : j ≤ n) :
    let J := ⌈2*X⌉₊
    8*((16*(J:ℝ))^j*p)*(J:ℝ) ≤ 24*(48:ℝ)^n*p*X^(j+1) := by
  intro J
  have hx : 0 ≤ X := zero_le_one.trans hX
  have hJ : (J:ℝ) ≤ 3*X :=
    (Nat.ceil_lt_add_one (show 0 ≤ 2*X by positivity)).le.trans
      (by linarith only [hX])
  have hbase : 16*(J:ℝ) ≤ 48*X := by linarith only [hJ]
  have hpow : (16*(J:ℝ))^j ≤ (48:ℝ)^n*X^j := by
    calc
      _ ≤ (48*X)^j := pow_le_pow_left₀ (by positivity) hbase j
      _ = (48:ℝ)^j*X^j := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hj) (pow_nonneg hx j)
  calc
    _ ≤ 8*(((48:ℝ)^n*X^j)*p)*(3*X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow hp) (by norm_num))
        hJ (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ X j]; ring

#print axioms mesh_layer_length
#print axioms mesh_degree_multiplier

/-- Pairing two lists costs at most four times the unrounded length
at the finer tolerance. The degree of layer j contributes X^(j+1),
while its length contributes X^(-2j), where X = u^(-a). -/
theorem paired_mesh_entropy (a u w C H : ℝ)
    (L : Fin ⌈1/a⌉₊ → ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (huw : u ≤ w)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hL0 : ∀ j, 0 ≤ L j)
    (hL : ∀ j, L j ≤ C*(u^(-a))^(j.val+1)*(H+u^(-a))) :
    let n := ⌈1/a⌉₊
    let N := fun x : ℝ => fun j : Fin n => ⌈(x^(a*(j.val:ℝ)))^2/x^2⌉₊
    (∑ j : Fin n, ((N u j + N w j : ℕ) : ℝ)*L j) ≤
      4*(n:ℝ)*C*(1/u^2)*u^(-a)*(H+u^(-a)) := by
  intro n N
  let X := u^(-a)
  have hX : 1 ≤ X := (Real.rpow_zero u).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_nonpos.mpr ha.le))
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hcap (j : Fin n) :
      ((N u j + N w j : ℕ) : ℝ) ≤ 4*(1/u^2)/X^(2*j.val) := by
    rw [Nat.cast_add]
    have h1 : (N u j : ℝ) ≤ 2*(1/u^2)/X^(2*j.val) :=
      mesh_layer_length a u u j.val ha hu hu1 le_rfl j.isLt
    have h2 : (N w j : ℝ) ≤ 2*(1/u^2)/X^(2*j.val) :=
      mesh_layer_length a u w j.val ha hu hu1 huw j.isLt
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hratio (j : ℕ) : X^(j+1)/X^(2*j) ≤ X := by
    apply (div_le_iff₀ (pow_pos hX0 _)).2
    rw [pow_succ, mul_comm X (X^(2*j))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX (by omega)) hX0.le
  have hterm (j : Fin n) :
      ((N u j + N w j : ℕ) : ℝ)*L j ≤ 4*C*(1/u^2)*X*(H+X) := by
    calc
      _ ≤ (4*(1/u^2)/X^(2*j.val))*(C*X^(j.val+1)*(H+X)) :=
        mul_le_mul (hcap j) (hL j) (hL0 j) (by positivity)
      _ = 4*C*(1/u^2)*(X^(j.val+1)/X^(2*j.val))*(H+X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hratio j.val) (by positivity)) (by positivity)
  calc
    _ ≤ ∑ _j : Fin n, 4*C*(1/u^2)*X*(H+X) := sum_le_sum (fun j _ => hterm j)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold X
      ring

#print axioms paired_mesh_entropy

/-- The local discrepancy estimate uses the same threshold as the
global grid. No bound on the number of records is required. -/
theorem paired_mesh_discrepancy {T : Type*} [Fintype T]
    (a u w C H q E r R : ℝ)
    (L : Fin ⌈1/a⌉₊ → ℝ) (nu : T → Fin ⌈1/a⌉₊ → ℕ)
    (d b : T → ℝ) (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1)
    (huw : u ≤ w) (hC : 0 ≤ C) (hH : 0 ≤ H) (hq : 0 < q) (hq1 : q ≤ 1)
    (hL : ∀ j, max (L j) (-Real.log q) ≤ C*(u^(-a))^(j.val+1)*(H+u^(-a)))
    (hnz : ∀ c, nu c ≠ 0)
    (hK : ∀ j, (∑ c, nu c j) ≤
      ⌈(u^(a*(j.val:ℝ)))^2/u^2⌉₊ + ⌈(w^(a*(j.val:ℝ)))^2/w^2⌉₊)
    (hb : ∀ c, 0 ≤ b c)
    (hd : ∀ c, |d c| ≤ meshThreshold q (layerCost L (nu c))*b c)
    (hE : (∑ c, (b c)^2) ≤ E) (hr : |r| ≤ R) :
    |(∑ c, d c)+r| ≤ Real.sqrt ((32*(4*(⌈1/a⌉₊:ℝ)*C*(1/u^2)*u^(-a)*(H+u^(-a))))*E)+R := by
  let n := ⌈1/a⌉₊
  let W := fun j : Fin n => max (L j) (-Real.log q)
  let K := fun j : Fin n =>
    ⌈(u^(a*(j.val:ℝ)))^2/u^2⌉₊ + ⌈(w^(a*(j.val:ℝ)))^2/w^2⌉₊
  let lam := fun c => Real.sqrt (32*layerCost W (nu c))
  have hw0 (j : Fin n) : 0 ≤ W j :=
    (neg_nonneg.mpr (Real.log_nonpos hq.le hq1)).trans (le_max_right _ _)
  have hl (c : T) : (lam c)^2 ≤ 32*∑ j, (nu c j : ℝ)*W j := by
    have h : 0 ≤ layerCost W (nu c) :=
      sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw0 j))
    exact (Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) h)).le
  have ht := threshold_profile_budget nu K W lam 32 (by norm_num) hw0 hK hl
  have hs := paired_mesh_entropy a u w C H W ha hu hu1 huw hC hH hw0 hL
  have hl' : (∑ c, (lam c)^2) ≤ 32*(4*(n:ℝ)*C*(1/u^2)*u^(-a)*(H+u^(-a))) :=
    ht.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  exact coloring_record_with_residual d lam b _ E r R (fun _ => Real.sqrt_nonneg _)
    hb (fun c => (hd c).trans (mul_le_mul_of_nonneg_right
      (mesh_threshold_comparison L (nu c) q hq hq1 (hnz c)) (hb c))) hl' hE hr

#print axioms paired_mesh_discrepancy

end PTWeightedRecord

