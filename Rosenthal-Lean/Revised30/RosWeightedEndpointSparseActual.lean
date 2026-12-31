import RosWeightedEndpointScales
open Finset
namespace RosWeighted
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {K : Type}
    [RCLike K] [InnerProductSpace ℝ K]

theorem endpoint_actual_sparse_witness (p t m : ℝ) (hp : 2 < p) (ht : 2 ≤ t)
    (hm : t^(p/2+2) ≤ m) (hn : (Fintype.card I:ℝ)=t*m)
    (S : Finset I) (hSs : (S.card:ℝ) ≤ t^2)
    (x : I → K) (hsupp : ∀ i∉ S, x i=0) (hx : endpointPower p x=1) :
    let w := m^(-(1/2-1/p))
    let B := t^(p/2-1)
    ∃ y : I → K, endpointXPower p w x=1 ∧ endpointXPower p w y=1 ∧
      endpointXPower p w (x+y) ≤ 1+((2:ℝ)^(p/2))/B ∧
      endpointXPower p w (x-y) ≤ 1+((2:ℝ)^(p/2))/B := by
  dsimp only
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < m := (Real.rpow_pos_of_pos ht0 _).trans_le hm
  have hm2 : t^2 ≤ m := by
    rw [← Real.rpow_two t]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤t) (by linarith : (2:ℝ)≤p/2+2)).trans hm
  have hmt : 2*t ≤ m := by nlinarith
  have hnt : t^2 ≤ t*m/2 := by nlinarith [mul_le_mul_of_nonneg_left hmt ht0.le]
  have hcard : (Sᶜ.card:ℝ) = t*m-(S.card:ℝ) := by
    rw [card_compl,Nat.cast_sub (card_le_univ _),hn]
  have hc : t*m/2 ≤ (Sᶜ.card:ℝ) := by linarith
  have hcpos : 0 < Sᶜ.card := by
    have hh : 0 < (Sᶜ.card:ℝ) := (by positivity : 0 < t*m/2).trans_le hc
    exact_mod_cast hh
  let w := m^(-(1/2-1/p))
  let B := t^(p/2-1)
  have hB : 1≤ B := Real.one_le_rpow (by linarith) (by linarith)
  obtain ⟨h1,h2,h3,h4⟩ := endpoint_witness_scales p t m (Sᶜ.card:ℝ) hp ht hm hc
  change w^2*(t^2)^(1-2/p) ≤ B⁻¹ at h1
  change w^(-p)*(Sᶜ.card:ℝ)^(1-p/2) ≤ (2:ℝ)^(p/2-1)/B at h2
  obtain ⟨y,hy1,hy2,hyp,hym⟩ := endpoint_complement_witness p w (t^2) ((2:ℝ)^(p/2-1)/B) B⁻¹ hp
    (Real.rpow_pos_of_pos hm0 _) S hcpos (sq_nonneg _) hSs
    (inv_nonneg.mpr (Real.rpow_nonneg ht0.le _)) h3 h4 h1 h2 x hsupp hx
  have hmixed := endpoint_mixed_scale p B hp hB
  exact ⟨y,hy1,hy2,hyp.trans hmixed,hym.trans hmixed⟩

theorem endpoint_actual_sparse_upper (p t m η : ℝ) (hp : 2 < p) (ht : 2 ≤ t)
    (hm : t^(p/2+2) ≤ m) (hn : (Fintype.card I:ℝ)=t*m)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (T : (I → K) →ₗ[K] (J → K))
    (hT : ∀ x, endpointXPower p (m^(-(1/2-1/p))) x ≤ endpointPower p (T x) ∧
      endpointPower p (T x) ≤ (2+η)*endpointXPower p (m^(-(1/2-1/p))) x)
    (S : Finset I) (hSs : (S.card:ℝ) ≤ t^2)
    (x : I → K) (hsupp : ∀ i∉ S, x i=0) (hx : endpointPower p x=1) :
    1 ≤ endpointPower p (T x) ∧ endpointPower p (T x) ≤ 1+η+3*((2:ℝ)^(p/2)/t^(p/2-1)) := by
  obtain ⟨y,hx1,hy1,hyp,hym⟩ := endpoint_actual_sparse_witness p t m hp ht hm hn S hSs x hsupp hx
  have hK : 0 ≤ 2+η := by linarith
  apply endpoint_sparse_upper p η ((2:ℝ)^(p/2)/t^(p/2-1)) hp hη hη1 (by positivity)
  · exact hx1.symm.trans_le (hT x).1
  · exact hy1.symm.trans_le (hT y).1
  · rw [← map_add]
    exact (hT (x+y)).2.trans (mul_le_mul_of_nonneg_left hyp hK)
  · rw [← map_sub]
    exact (hT (x-y)).2.trans (mul_le_mul_of_nonneg_left hym hK)

#print axioms endpoint_actual_sparse_witness
#print axioms endpoint_actual_sparse_upper
end
end RosWeighted
