import RosWeightedEndpointRowBound
open Finset
namespace RosWeighted
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {K : Type}
  [RCLike K] [InnerProductSpace ℝ K]

theorem endpoint_column_bound (p w C : ℝ) (hp : 0<p) (hw : 0≤w) (hw1 : w≤1)
    (T : (I → K) →ₗ[K] (J → K))
    (hT : ∀ x, endpointPower p (T x) ≤ C*endpointXPower p w x) (i : I) :
    (∑ j, ‖endpointRow T j i‖^p)≤C := by
  let x : I→K := Pi.single i 1
  have hxp : endpointPower p x=1 := by
    unfold endpointPower
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ hji
      simp [x,Pi.single_eq_of_ne hji,Real.zero_rpow hp.ne']
    · simp
  have hx2 : (∑ j, ‖x j‖^2)=1 := by
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ hji
      simp [x,Pi.single_eq_of_ne hji]
    · simp
  have hX : endpointXPower p w x=1 := by
    unfold endpointXPower
    rw [hxp,hx2,Real.one_rpow,mul_one,max_eq_left]
    exact (Real.rpow_le_rpow hw hw1 hp.le).trans_eq (Real.one_rpow _)
  have h := hT x
  rw [hX,mul_one] at h
  exact h

def endpointAggregateConstant (p : ℝ) : ℝ :=
  (3:ℝ)^(p/2)*(6+Real.sqrt (3*(1+3*(2:ℝ)^(p/2))*endpointDefectConstant p))

theorem endpointAggregateConstant_pos (p : ℝ) : 0<endpointAggregateConstant p := by
  unfold endpointAggregateConstant
  positivity

theorem endpoint_aggregate (p : ℝ) (hp : 2<p) (t m : ℕ) (ht : 2≤t)
    (hm : (t:ℝ)^(p/2+2)≤m) (hn : Fintype.card I=t*m)
    (η : ℝ) (hη : 0≤η) (hη1 : η≤1)
    (T : (I → K) →ₗ[K] (J → K))
    (hT : ∀ x, endpointXPower p ((m:ℝ)^(-(1/2-1/p))) x ≤ endpointPower p (T x) ∧
      endpointPower p (T x) ≤ (2+η)*endpointXPower p ((m:ℝ)^(-(1/2-1/p))) x) :
    let n := (Fintype.card I:ℝ)
    let N := (Fintype.card J:ℝ)
    let B := (t:ℝ)^(p/2-1)
    let H := η+B⁻¹
    (∑ j, (∑ i, ‖endpointRow T j i‖^2)^(p/2)) ≤
      endpointAggregateConstant p*(n+Real.sqrt (H*n*N)+N/B^2) := by
  classical
  dsimp only
  let n := (Fintype.card I:ℝ)
  let N := (Fintype.card J:ℝ)
  let B := (t:ℝ)^(p/2-1)
  let H := η+B⁻¹
  let A := η+3*((2:ℝ)^(p/2)/B)
  let L := 1+3*(2:ℝ)^(p/2)
  let c := endpointDefectConstant p
  let P := fun j => ∑ i, ‖endpointRow T j i‖^p
  let w := (m:ℝ)^(-(1/2-1/p))
  have ht1 : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have ht0 : 0<(t:ℝ) := by linarith
  have hB : 0<B := Real.rpow_pos_of_pos ht0 _
  have hH : 0≤H := add_nonneg hη (inv_nonneg.mpr hB.le)
  have hA : 0≤A := by unfold A; positivity
  have hL : 0≤L := by unfold L; positivity
  have hc : 0≤c := (endpointDefectConstant_pos hp).le
  have hn0 : 0≤n := Nat.cast_nonneg _
  have hN0 : 0≤N := Nat.cast_nonneg _
  have hAL : A≤L*H := by
    unfold A L H
    rw [div_eq_mul_inv]
    have hh := mul_nonneg hη (show 0≤3*(2:ℝ)^(p/2) by positivity)
    nlinarith [inv_nonneg.mpr hB.le]
  have hP j : 0≤P j := sum_nonneg fun i _=>Real.rpow_nonneg (norm_nonneg _) _
  have hm1 : (1:ℝ)≤m := (Real.one_le_rpow ht1 (by linarith : 0≤p/2+2)).trans hm
  have hw : 0≤w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hw1 : w≤1 := by
    unfold w
    apply Real.rpow_le_one_of_one_le_of_nonpos hm1
    have hp0 : 0<p := by linarith
    exact neg_nonpos.mpr (sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith)))
  have hsum : ∑ j,P j≤3*n := by
    unfold P
    rw [sum_comm]
    calc
      _ ≤ ∑ i : I, (2+η) := sum_le_sum fun i _=> endpoint_column_bound p w (2+η) (by linarith) hw hw1 T (fun x=>(hT x).2) i
      _ = n*(2+η) := by simp [n]; ring
      _ ≤ 3*n := by nlinarith
  have hcs := Real.sum_sqrt_mul_sqrt_le (f := fun _ : J => (1:ℝ)) (g := P)
    univ (fun _ => zero_le_one) fun j => hP j
  simp only [Real.sqrt_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  have hcs' : (∑ j,Real.sqrt (P j))≤Real.sqrt N * Real.sqrt (3*n) :=
    hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _))
  have hmix : Real.sqrt (c*A) * (∑ j,Real.sqrt (P j)) ≤
      Real.sqrt (3*L*c)*Real.sqrt (H*n*N) := by
    calc
      _ ≤ Real.sqrt (c*(L*H))*(Real.sqrt N * Real.sqrt (3*n)) :=
        mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAL hc)) hcs'
          (sum_nonneg fun j _=>Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (3*L*c)*Real.sqrt (H*n*N) := by
        rw [← Real.sqrt_mul hN0,← Real.sqrt_mul (mul_nonneg hc (mul_nonneg hL hH)),
          ← Real.sqrt_mul (by positivity : 0≤3*L*c)]
        congr 1
        ring
  have hrows := sum_le_sum (s:=univ) (fun j _ => endpoint_row_bound p hp t m ht hm hn η hη hη1 T hT j)
  change (∑ j, (∑ i, ‖endpointRow T j i‖^2)^(p/2)) ≤
    ∑ j, (3:ℝ)^(p/2)*(P j+(c*A)^(1/2:ℝ)*(P j)^(1/2:ℝ)+3/B^2) at hrows
  simp_rw [← Real.sqrt_eq_rpow] at hrows
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hrows
  change _ ≤ endpointAggregateConstant p*(n+Real.sqrt (H*n*N)+N/B^2)
  refine hrows.trans ?_
  unfold endpointAggregateConstant
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  change (∑ j, P j)+Real.sqrt (c*A)*(∑ j, Real.sqrt (P j))+N*(3/B^2) ≤
    (6+Real.sqrt (3*L*c))*(n+Real.sqrt (H*n*N)+N/B^2)
  have hs0 : 0≤Real.sqrt (3*L*c) := Real.sqrt_nonneg _
  have hs1 : 0≤Real.sqrt (H*n*N) := Real.sqrt_nonneg _
  have htail : 0≤N/B^2 := by positivity
  rw [show N*(3/B^2)=3*(N/B^2) by ring]
  nlinarith only [hsum, hmix, mul_nonneg hs0 hn0, mul_nonneg hs0 htail, hn0, hs1, htail]
#print axioms endpoint_aggregate
end
end RosWeighted
