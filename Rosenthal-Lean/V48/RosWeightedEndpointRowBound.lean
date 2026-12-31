import RosWeightedEndpointTailActual
open Finset
namespace RosWeighted
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {K : Type}
  [RCLike K] [InnerProductSpace ℝ K]

theorem endpoint_sum_three_pow (p a b c : ℝ) (hp : 0 ≤ p) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (a+b+c)^p ≤ (3:ℝ)^p*(a^p+b^p+c^p) := by
  let m := max a (max b c)
  have hma : a≤m := le_max_left _ _
  have hmb : b≤m := (le_max_left b c).trans (le_max_right a _)
  have hmc : c≤m := (le_max_right b c).trans (le_max_right a _)
  have hm0 : 0≤m := ha.trans hma
  have hsum : a+b+c≤3*m := by linarith
  have hmPow : m^p≤a^p+b^p+c^p := by
    unfold m
    rcases le_total b c with h|h
    · rw [max_eq_right h]
      rcases le_total a c with h'|h'
      · rw [max_eq_right h']; linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p, Real.rpow_nonneg hc p]
      · rw [max_eq_left h']; linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p, Real.rpow_nonneg hc p]
    · rw [max_eq_left h]
      rcases le_total a b with h'|h'
      · rw [max_eq_right h']; linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p, Real.rpow_nonneg hc p]
      · rw [max_eq_left h']; linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p, Real.rpow_nonneg hc p]
  calc
    _ ≤ (3*m)^p := Real.rpow_le_rpow (by positivity) hsum hp
    _ = (3:ℝ)^p*m^p := Real.mul_rpow (by norm_num) hm0
    _ ≤ _ := mul_le_mul_of_nonneg_left hmPow (Real.rpow_nonneg (by norm_num) _)

/-- The ordered head/middle/tail bound for a single row, with constants
that are independent of dimensions and distortion increments. -/
theorem endpoint_row_bound (p : ℝ) (hp : 2<p) (t m : ℕ) (ht : 2≤t)
    (hm : (t:ℝ)^(p/2+2)≤m) (hn : Fintype.card I=t*m)
    (η : ℝ) (hη : 0≤η) (hη1 : η≤1)
    (T : (I → K) →ₗ[K] (J → K))
    (hT : ∀ x, endpointXPower p ((m:ℝ)^(-(1/2-1/p))) x ≤ endpointPower p (T x) ∧
      endpointPower p (T x) ≤ (2+η)*endpointXPower p ((m:ℝ)^(-(1/2-1/p))) x)
    (j : J) :
    let B := (t:ℝ)^(p/2-1)
    let A := η+3*((2:ℝ)^(p/2)/B)
    let P := ∑ i, ‖endpointRow T j i‖^p
    (∑ i, ‖endpointRow T j i‖^2)^(p/2) ≤ (3:ℝ)^(p/2)*
      (P+(endpointDefectConstant p*A)^(1/2:ℝ)*P^(1/2:ℝ)+3/B^2) := by
  classical
  dsimp only
  let B := (t:ℝ)^(p/2-1)
  let A := η+3*((2:ℝ)^(p/2)/B)
  let w := (m:ℝ)^(-(1/2-1/p))
  let D := (3:ℝ)^(1/p)
  let a := endpointRow T j
  let P := ∑ i, ‖a i‖^p
  have hp0 : 0<p := by linarith
  have ht0 : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hm0 : 0<(m:ℝ) := (Real.rpow_pos_of_pos ht0 _).trans_le hm
  have ht2 : (2:ℝ)≤t := by exact_mod_cast ht
  have hB0 : 0<B := Real.rpow_pos_of_pos ht0 _
  have hA0 : 0≤A := by unfold A; positivity
  have hw : 0<w := Real.rpow_pos_of_pos hm0 _
  have hD : 0<D := Real.rpow_pos_of_pos (by norm_num) _
  have hDp : D^p=3 := by unfold D; rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤3),show (1/p)*p=1 by field_simp,Real.rpow_one]
  have hP0 : 0≤P := sum_nonneg fun i _=>Real.rpow_nonneg (norm_nonneg _) _
  have hmt : (t:ℝ)^2≤m := by
    rw [← Real.rpow_two (t:ℝ)]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤t) (by linarith : (2:ℝ)≤p/2+2)).trans hm
  have htn : t^2≤Fintype.card I := by
    rw [hn]
    have ht' : t≤m := by exact_mod_cast (show (t:ℝ)≤m by nlinarith)
    nlinarith
  obtain ⟨S,i,hi,hSc,hmax,horder⟩ := endpoint_top_set (fun i=>‖a i‖) (t^2) (pow_pos (show 0<t by omega) _) htn
  have hSc' : (S.card:ℝ)=(t:ℝ)^2 := by exact_mod_cast hSc
  have hn' : (Fintype.card I:ℝ)=(t:ℝ)*(m:ℝ) := by exact_mod_cast hn
  have hlo (x : I→K) : endpointPower p x≤endpointPower p (T x) := (le_max_left _ _).trans (hT x).1
  have hup (x : I→K) (hsupp : ∀ k∉S, x k=0) :
      endpointPower p (T x) ≤ (1+A)*endpointPower p x := by
    simpa only [A,B,add_assoc] using endpoint_actual_sparse_nonunit p (t:ℝ) (m:ℝ) η hp ht2 hm hn' hη hη1 T hT S hSc'.le x hsupp
  have hmix : (∑ k∈ S.erase i, ‖a k‖^2)^(p/2) ≤ (endpointDefectConstant p*A)^(1/2:ℝ)*P^(1/2:ℝ) := by
    apply (endpoint_middle_power p A hp hA0 T j S i hi hmax hlo hup).trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (mul_nonneg (endpointDefectConstant_pos hp).le hA0) _)
    apply Real.rpow_le_rpow (sum_nonneg fun k _=>Real.rpow_nonneg (norm_nonneg _) _) _ (by norm_num)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  have hwS : w^2*(S.card:ℝ)^(1-2/p)≤1 := by
    rw [hSc']
    obtain ⟨h1,_,h3,_⟩ := endpoint_witness_scales p (t:ℝ) (m:ℝ) ((t:ℝ)*(m:ℝ)/2) hp ht2 hm le_rfl
    exact h1.trans h3
  have hU (x : I→K) (hsupp : ∀ i∉S, x i=0) (hx : endpointPower p x=1) :
      endpointPower p (T x) ≤ D^p := by
    have hxx := endpoint_sparse_euclidean p (S.card:ℝ) hp (Nat.cast_nonneg _) S le_rfl x hsupp hx
    have hx2 := (mul_le_mul_of_nonneg_left hxx (sq_nonneg w)).trans hwS
    have hx2p := Real.rpow_le_rpow (show 0≤w^2*(∑ i, ‖x i‖^2) by positivity) hx2 (show 0≤p/2 by linarith)
    rw [Real.one_rpow] at hx2p
    have hX : endpointXPower p w x=1 := by
      unfold endpointXPower
      rw [hx,endpoint_weighted_quadratic p w _ hw.le (sum_nonneg fun i _=>sq_nonneg _),max_eq_left hx2p]
    have hh := (hT x).2
    change endpointPower p (T x) ≤ (2+η)*endpointXPower p w x at hh
    rw [hX,hDp] at *
    linarith
  have hTailEntry (l : I) (hl : l∉ S) : ‖a l‖≤D*(S.card:ℝ)^(-(p-1)/p) :=
    endpoint_tail_entry p D hp hD T j S (card_pos.mpr ⟨i,hi⟩) hU l (fun k hk=>horder k hk l hl)
  let r := Real.sqrt (∑ k∈Sᶜ, ‖a k‖^2)
  have hr : r^2=∑ k∈Sᶜ, ‖a k‖^2 := Real.sq_sqrt (sum_nonneg fun k _=>sq_nonneg _)
  have htest := endpoint_tail_test p D w (D*(S.card:ℝ)^(-(p-1)/p)) hp hD hw.le
    (mul_nonneg hD.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) T j S
    (fun x=>by rw [hDp]; exact (hT x).2.trans (mul_le_mul_of_nonneg_right (by linarith) ((endpointPower_nonneg p x).trans (le_max_left _ _)))) hTailEntry
  have hwtail : w ≤ (S.card:ℝ)^(-(1/2-1/p)) := by
    unfold w
    rw [hSc']
    exact Real.rpow_le_rpow_of_nonpos (by positivity : 0<(t:ℝ)^2) hmt
      (neg_nonpos.mpr (sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))))
  have hrbound := endpoint_tail_bound p D (S.card:ℝ) w (D*(S.card:ℝ)^(-(p-1)/p)) r hp hD
    (by exact_mod_cast (card_pos.mpr ⟨i,hi⟩)) hw.le (by positivity) (Real.sqrt_nonneg _) le_rfl hwtail htest
  rw [hSc'] at hrbound
  have htail := endpoint_tail_scale p D (t:ℝ) r hp hD ht0 (Real.sqrt_nonneg _) hrbound
  rw [hDp] at htail
  have htail' : (∑ k∈Sᶜ, ‖a k‖^2)^(p/2)≤3/B^2 := by
    rw [← hr,← Real.rpow_two r,← Real.rpow_mul (Real.sqrt_nonneg _),show (2:ℝ)*(p/2)=p by ring]
    exact htail
  have hsplit : (∑ k, ‖a k‖^2)=‖a i‖^2+(∑ k∈S.erase i,‖a k‖^2)+(∑ k∈Sᶜ,‖a k‖^2) := by
    rw [← sum_add_sum_compl S (fun k=>‖a k‖^2),← sum_erase_add S (fun k=>‖a k‖^2) hi]
    ring
  have hiP : ‖a i‖^p≤P := single_le_sum (fun k _=>Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i)
  change (∑ i, ‖a i‖^2)^(p/2)≤(3:ℝ)^(p/2)*(P+(endpointDefectConstant p*A)^(1/2:ℝ)*P^(1/2:ℝ)+3/B^2)
  rw [hsplit]
  refine (endpoint_sum_three_pow (p/2) _ _ _ (by linarith) (sq_nonneg _) (sum_nonneg fun k _=>sq_nonneg _) (sum_nonneg fun k _=>sq_nonneg _)).trans ?_
  rw [← Real.rpow_two (‖a i‖),← Real.rpow_mul (norm_nonneg _),show (2:ℝ)*(p/2)=p by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hiP hmix) htail') (Real.rpow_nonneg (by norm_num) _)

#print axioms endpoint_row_bound
end
end RosWeighted
