import RosWeightedEndpointTop
open Finset
namespace RosWeighted
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {K : Type}
  [RCLike K] [InnerProductSpace ℝ K]

theorem endpoint_top_dual_bound (p D : ℝ) (hp : 2 < p) (hD : 0 < D)
    (T : (I → K) →ₗ[K] (J → K)) (j : J) (S : Finset I)
    (hU : ∀ x : I → K, (∀ i∉ S, x i=0) → endpointPower p x=1 →
      endpointPower p (T x) ≤ D^p) :
    (∑ i∈S, ‖endpointRow T j i‖^(p/(p-1))) ≤ D^(p/(p-1)) := by
  classical
  let A := ∑ i∈S, ‖endpointRow T j i‖^(p/(p-1))
  have hA0 : 0≤A := sum_nonneg fun i _=>Real.rpow_nonneg (norm_nonneg _) _
  by_cases hAz : A=0
  · rw [show (∑ i∈S, ‖endpointRow T j i‖^(p/(p-1)))=A from rfl,hAz]
    exact Real.rpow_nonneg hD.le _
  have hA : 0<A := lt_of_le_of_ne hA0 (Ne.symm hAz)
  obtain ⟨x,hxs,hx,hrow⟩ := endpoint_dual_attain p hp (endpointRow T j) S hA
  have h1 : ‖T x j‖^p ≤ D^p := (single_le_sum (fun i _=>Real.rpow_nonneg (norm_nonneg _) _) (mem_univ j)).trans (hU x hxs hx)
  rw [endpoint_row_identity T j x,hrow,← Real.rpow_mul hA0,
    show ((p-1)/p)*p=p-1 by field_simp] at h1
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) h1 (one_div_nonneg.mpr (show 0≤p-1 by linarith))
  rw [← Real.rpow_mul hA0,← Real.rpow_mul hD.le,show (p-1)*(1/(p-1))=1 by field_simp [show p-1≠0 by linarith],Real.rpow_one] at h2
  simpa [A,div_eq_mul_inv] using h2

theorem endpoint_tail_entry (p D : ℝ) (hp : 2 < p) (hD : 0 < D)
    (T : (I → K) →ₗ[K] (J → K)) (j : J) (S : Finset I) (hs : 0<S.card)
    (hU : ∀ x : I → K, (∀ i∉ S, x i=0) → endpointPower p x=1 →
      endpointPower p (T x) ≤ D^p)
    (l : I) (hl : ∀ k∈S, ‖endpointRow T j l‖≤‖endpointRow T j k‖) :
    ‖endpointRow T j l‖ ≤ D*(S.card:ℝ)^(-(p-1)/p) := by
  let r := p/(p-1)
  let a := ‖endpointRow T j l‖
  let c := (S.card:ℝ)
  have hr : 0<r := div_pos (by linarith) (by linarith)
  have hc : 0<c := by dsimp [c]; exact_mod_cast hs
  have hsum : c*a^r ≤ ∑ k∈ S, ‖endpointRow T j k‖^r := by
    unfold c
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun k hk=>Real.rpow_le_rpow (norm_nonneg _) (hl k hk) hr.le
  have h := hsum.trans (endpoint_top_dual_bound p D hp hD T j S hU)
  have hpow : a^r ≤ (D*c^(-(p-1)/p))^r := by
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hc.le _),← Real.rpow_mul hc.le,
      show (-(p-1)/p)*r=(-1:ℝ) by dsimp [r]; field_simp [show p-1≠0 by linarith] <;> ring,
      Real.rpow_neg_one,← div_eq_mul_inv]
    exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using h)
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr).mp hpow

/-- The tail vector is tested directly in the original linear map. -/
theorem endpoint_tail_test (p D w L : ℝ) (hp : 2<p) (hD : 0<D) (hw : 0≤w) (hL : 0≤L)
    (T : (I → K) →ₗ[K] (J → K)) (j : J) (S : Finset I)
    (hT : ∀ x, endpointPower p (T x) ≤ D^p*endpointXPower p w x)
    (hLbound : ∀ i∉S, ‖endpointRow T j i‖ ≤ L) :
    let r := Real.sqrt (∑ i∈Sᶜ, ‖endpointRow T j i‖^2)
    r^2 ≤ D*max (L^(1-2/p)*r^(2/p)) (w*r) := by
  classical
  dsimp only
  let a := endpointRow T j
  let x : I → K := fun i=>if i∈Sᶜ then star (a i) else 0
  let V := ∑ i∈Sᶜ, ‖a i‖^2
  let r := Real.sqrt V
  have hV : 0≤V := sum_nonneg fun i _=>sq_nonneg _
  have hr : r^2=V := Real.sq_sqrt hV
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hnorm (i : I) : ‖x i‖=if i∈Sᶜ then ‖a i‖ else 0 := by
    by_cases h : i∈Sᶜ
    · simp only [x,if_pos h,norm_star]
    · simp only [x,if_neg h,norm_zero]
  have hfilter : (univ : Finset I).filter (fun i=>i∈Sᶜ)=Sᶜ := by ext i; simp
  have hx2 : (∑ i, ‖x i‖^2)=V := by
    simp_rw [hnorm]
    have hpoint (i : I) : (if i∈Sᶜ then ‖a i‖ else 0)^2=if i∈Sᶜ then ‖a i‖^2 else 0 := by split <;> simp
    simp_rw [hpoint]
    rw [← sum_filter,hfilter]
  have hxp : endpointPower p x ≤ L^(p-2)*V := by
    unfold endpointPower
    simp_rw [hnorm]
    have hpoint (i : I) : (if i∈Sᶜ then ‖a i‖ else 0)^p=if i∈Sᶜ then ‖a i‖^p else 0 := by
      split <;> simp [Real.zero_rpow (by linarith : p≠0)]
    simp_rw [hpoint]
    rw [← sum_filter,hfilter]
    unfold V
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' : i∉ S := mem_compl.mp hi
    have h := Real.rpow_le_rpow (norm_nonneg (a i)) (hLbound i hi') (by linarith : 0≤p-2)
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖a i‖)
    by_cases hz : ‖a i‖=0
    · simp [hz,Real.zero_rpow (by linarith : p≠0)]
    · rwa [← Real.rpow_two (‖a i‖),← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)),
       show p-2+2=p by ring,Real.rpow_two] at h'
  have hrowEq : T x j = ((V:ℝ):K) := by
    rw [endpoint_row_identity]
    have hpnt (i : I) : a i*x i = if i∈Sᶜ then ((‖a i‖^2:ℝ):K) else 0 := by
      by_cases hi : i∈Sᶜ
      · simp only [x,if_pos hi]
        simpa only [RCLike.ofReal_pow] using (RCLike.mul_conj (a i))
      · simp only [x,if_neg hi,mul_zero]
    change (∑ i, a i*x i)=_
    simp_rw [hpnt]
    rw [← sum_filter,hfilter,← RCLike.ofReal_sum]
  have htest : V^p ≤ D^p*max (L^(p-2)*V) (w^p*V^(p/2)) := by
    have h1 : ‖T x j‖^p ≤ endpointPower p (T x) :=
      single_le_sum (fun i _=>Real.rpow_nonneg (norm_nonneg _) _) (mem_univ j)
    rw [hrowEq,RCLike.norm_ofReal,abs_of_nonneg hV] at h1
    have h2 := (hT x)
    unfold endpointXPower at h2
    rw [hx2] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (max_le_max hxp le_rfl) (Real.rpow_nonneg hD.le _))
  let A := L^(1-2/p)*r^(2/p)
  let B := w*r
  have hA0 : 0≤A := by unfold A; positivity
  have hB0 : 0≤B := mul_nonneg hw hr0
  have hA : A^p=L^(p-2)*V := by
    unfold A
    rw [Real.mul_rpow (Real.rpow_nonneg hL _) (Real.rpow_nonneg hr0 _),← Real.rpow_mul hL,← Real.rpow_mul hr0,
      show (1-2/p)*p=p-2 by field_simp,show (2/p)*p=2 by field_simp,Real.rpow_two,hr]
  have hB : B^p=w^p*V^(p/2) := by
    unfold B
    rw [Real.mul_rpow hw hr0,show r^p = V^(p/2) by
      unfold r; rw [Real.sqrt_eq_rpow,← Real.rpow_mul hV,show (1/2:ℝ)*p=p/2 by ring]]
  have hp0 : 0<p := by linarith
  have hmax : (max A B)^p=max (A^p) (B^p) := by
    rcases le_total A B with h|h
    · rw [max_eq_right h,max_eq_right (Real.rpow_le_rpow hA0 h hp0.le)]
    · rw [max_eq_left h,max_eq_left (Real.rpow_le_rpow hB0 h hp0.le)]
  rw [← hA,← hB,← hmax,← Real.mul_rpow hD.le (hA0.trans (le_max_left _ _))] at htest
  change r^2 ≤ D*max A B
  rw [hr]
  exact (Real.rpow_le_rpow_iff hV (mul_nonneg hD.le (hA0.trans (le_max_left _ _))) hp0).mp htest

#print axioms endpoint_top_dual_bound
#print axioms endpoint_tail_entry
#print axioms endpoint_tail_test
end
end RosWeighted
