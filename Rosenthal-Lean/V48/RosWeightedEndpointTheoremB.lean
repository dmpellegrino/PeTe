import RosWeightedEndpointSequence
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1≤p)]
variable (K : Type) [RCLike K] [InnerProductSpace ℝ K]

/-- Minimum dimension among embeddings at the given distortion.
The theorem below ensures nonemptiness at every use of this definition. -/
def endpointMinDim {n : ℕ} (w : Fin n→ℝ) (d : ℝ) : ℕ :=
  sInf {N : ℕ | Fits p (K:=K) w d N}

theorem endpointMinDim_fits {n : ℕ} (w : Fin n→ℝ) (d : ℝ)
    (h : ∃ N, Fits p (K:=K) w d N) : Fits p (K:=K) w d (endpointMinDim p K w d) :=
  Nat.sInf_mem h

theorem endpointMinDim_le {n N : ℕ} (w : Fin n→ℝ) (d : ℝ)
    (h : Fits p (K:=K) w d N) : endpointMinDim p K w d≤N := Nat.sInf_le h

set_option maxHeartbeats 1600000 in
theorem endpoint_theoremB (hp : 2<p.toReal)
    (hupper : ∃ D : ℝ, 0<D ∧ ∀ (n : ℕ) (hn : 0<n) (w : Fin n→ℝ),
      (∀ i, 0≤w i) → (∀ i, w i≤1) →
      ∃ N : ℕ, Fits p (K:=K) w 2 N ∧
        (N:ℝ) ≤ D*((n:ℝ)+(∑ i, (w i)^(2*p.toReal/(p.toReal-1)))^(p.toReal-1)))
    (hcrit : ∀ (n : ℕ) (w : Fin n→ℝ), (∀ i, 0≤w i) → (∀ i, w i≤1) →
      ∃ N : ℕ, Fits p (K:=K) w ((2:ℝ)^(1/p.toReal)) N) :
    ∃ C : ℝ, 0<C ∧ ∃ t₀ : ℕ, 2≤t₀ ∧ ∀ t≥t₀,
      t≤endpointN p.toReal t ∧
      (∀ i, 0≤endpointW p.toReal t i) ∧ (∀ i, endpointW p.toReal t i≤1) ∧
      Fits p (K:=K) (endpointW p.toReal t) 2 (endpointMinDim p K (endpointW p.toReal t) 2) ∧
      ∀ η : ℝ, 0≤η → η≤1 →
        Fits p (K:=K) (endpointW p.toReal t) ((2+η)^(1/p.toReal))
          (endpointMinDim p K (endpointW p.toReal t) ((2+η)^(1/p.toReal))) ∧
        (endpointMinDim p K (endpointW p.toReal t) 2:ℝ) ≤
          C*(η+(endpointN p.toReal t:ℝ)^(-(p.toReal-2)/(p.toReal+6)))*
            (endpointMinDim p K (endpointW p.toReal t) ((2+η)^(1/p.toReal)):ℝ) := by
  obtain ⟨D,hD,hu⟩ := hupper
  obtain ⟨c,hc,hq⟩ := endpoint_quantitative_fits (K:=K) p hp
  let r := p.toReal
  let α := (r-2)/(r+6)
  let L := (2:ℝ)^α
  let Q := max (16*c^2) (4*c)
  have hr : 2<r := hp
  have hr0 : 0<r := by linarith
  have hα : 0≤α := div_nonneg (by linarith) (by linarith)
  have hL : 1≤L := Real.one_le_rpow (by norm_num) hα
  have hL0 : 0<L := by linarith
  have hQ : 0<Q := (show 0<4*c by positivity).trans_le (le_max_right _ _)
  let C := 2*D*Q*L
  have hC : 0<C := by unfold C; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge ((2*c)^(1/(r/2-1)))
  let t₀ := max 2 k
  refine ⟨C,hC,t₀,le_max_left _ _,?_⟩
  intro t ht
  have ht2 : 2≤t := (le_max_left _ k).trans ht
  have ht1 : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have ht0 : 0<(t:ℝ) := by linarith
  have hk' : (k:ℝ)≤t := by exact_mod_cast ((le_max_right 2 k).trans ht)
  let m := endpointM r t
  let n := endpointN r t
  let w := endpointW r t
  let B := (t:ℝ)^(r/2-1)
  obtain ⟨hm,hm',htn,hw,hw1⟩ := endpoint_sequence_props r hr t ht2
  have hB1 : 1≤B := Real.one_le_rpow ht1 (by linarith)
  have hB0 : 0<B := by linarith
  have hn : 0<n := by exact lt_of_lt_of_le (by omega : 0<t) htn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hlarge : 2*c≤B := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0≤2*c) _) (hk.trans hk') (by linarith : 0≤r/2-1)
    rw [← Real.rpow_mul (by positivity : 0≤2*c),show 1/(r/2-1)*(r/2-1)=1 by exact one_div_mul_cancel (by linarith : r/2-1≠0),Real.rpow_one] at hh
    exact hh
  obtain ⟨M,hM,hMb⟩ := hu n hn w hw hw1
  have hmin2 := endpointMinDim_fits p K w 2 ⟨M,hM⟩
  have hmin2le : (endpointMinDim p K w 2:ℝ)≤M := by exact_mod_cast endpointMinDim_le p K w 2 hM
  have hcost : (∑ i, (w i)^(2*r/(r-1)))^(r-1)=(n:ℝ)*B^2 :=
    endpoint_sequence_cost r hr t ht2
  have hnB : (n:ℝ)≤(n:ℝ)*B^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1≤B^2 by nlinarith) hn0.le
  have hU : (endpointMinDim p K w 2:ℝ)≤2*D*(n:ℝ)*B^2 := by
    refine (hmin2le.trans hMb).trans ?_
    rw [hcost]
    nlinarith [mul_le_mul_of_nonneg_left hnB hD.le]
  refine ⟨htn,hw,hw1,hmin2,?_⟩
  intro η hη hη1
  let d := (2+η)^(1/r)
  have hd : (2:ℝ)^(1/r)≤d := Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
  obtain ⟨N,hN⟩ := hcrit n w hw hw1
  have hex : ∃ N, Fits p (K:=K) w d N := ⟨N,fits_increase p w hd hN⟩
  have hmin := endpointMinDim_fits p K w d hex
  refine ⟨hmin,?_⟩
  let Z := endpointMinDim p K w d
  have hquant : (n:ℝ)*B^2≤Q*(η+B⁻¹)*Z := by
    have hh := hq t m Z η ht2 hm hη hη1 hlarge hmin
    simpa only [n,endpointN,Nat.cast_mul,B,Q,m] using hh
  have hscale := endpoint_quantitative_scale r (t:ℝ) (m:ℝ) hr (by exact_mod_cast ht2) hm hm'
  have hscale' : (n:ℝ)^α≤L*B := by
    simpa only [n,endpointN,Nat.cast_mul,L,B,α,m] using hscale.2
  have hnp : 0<(n:ℝ)^α := Real.rpow_pos_of_pos hn0 _
  have hInv : B⁻¹≤L*((n:ℝ)^α)⁻¹ := by
    rw [← div_eq_mul_inv,inv_eq_one_div]
    exact (div_le_div_iff₀ hB0 hnp).mpr (by simpa [mul_comm] using hscale')
  have hH : η+B⁻¹≤L*(η+((n:ℝ)^α)⁻¹) := by
    rw [mul_add]
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hη) hInv
  have hquant' := mul_le_mul_of_nonneg_left hquant (show 0≤2*D by positivity)
  have hH' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hQ.le) (show 0≤(Z:ℝ) by positivity)
  have hH'' := mul_le_mul_of_nonneg_left hH' (show 0≤2*D by positivity)
  change (endpointMinDim p K w 2:ℝ) ≤ C*(η+(n:ℝ)^(-(r-2)/(r+6)))*Z
  rw [show -(r-2)/(r+6)= -α by unfold α; ring,Real.rpow_neg hn0.le]
  unfold C
  calc
    _ ≤ 2*D*(n:ℝ)*B^2 := hU
    _ = (2*D)*((n:ℝ)*B^2) := by ring
    _ ≤ (2*D)*(Q*(η+B⁻¹)*Z) := hquant'
    _ ≤ (2*D)*(Q*(L*(η+((n:ℝ)^α)⁻¹))*Z) := hH''
    _ = _ := by ring

#print axioms endpoint_theoremB
end
end RosWeighted
