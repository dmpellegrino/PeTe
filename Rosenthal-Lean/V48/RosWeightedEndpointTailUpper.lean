import RosWeightedEndpointQuantitativeFits
import RosWeightedNearDelta
import RosWeightedGeometricNetFinal
import RosWeightedGaussTransferBeta
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]
variable (p : ℝ≥0∞) [Fact (1≤p)]

/-- The cutoff-zero upper bound needs no Euclidean frame, and is sufficient
for the special near-critical witnesses. -/
theorem endpoint_tail_upper (hp : 2<p.toReal)
    (beta : ℝ) (hbeta : 0<beta) (phaseOK : K→Prop)
    (hsampling : SamplingApproximation p.toReal beta phaseOK) :
    ∃ D : ℝ, 0<D ∧ ∀ (n : ℕ) (hn : 0<n) (w : Fin n→ℝ),
      (∀ i, 0≤w i) → (∀ i, w i≤1) →
      ∃ N : ℕ, Fits p (K:=K) w 2 N ∧
        (N:ℝ) ≤ D*((n:ℝ)+(∑ i, (w i)^(2*p.toReal/(p.toReal-1)))^(p.toReal-1)) := by
  let r := p.toReal
  have hr : 2<r := hp
  let C₁ := (2:ℝ)^(alpha r*(2*r/(r-1)))
  let C₂ := (2:ℝ)^(1/(r-1))/((2:ℝ)^(1/(r-1))-1)+2
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hC₂ : 0≤C₂ := by
    have hh : 1<(2:ℝ)^(1/(r-1)) := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr (by linarith))
    exact add_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (sub_nonneg.mpr hh.le)) (by norm_num)
  have hd : (2:ℝ)^(1/r)<2 := by
    -- use the direct exponent comparison, avoiding dependence on the field.
    simpa only [Real.rpow_one] using
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(2:ℝ)) (show 1/r<1 by (exact (div_lt_iff₀ (by linarith : 0<r)).mpr (by linarith))))
  obtain ⟨δ,hδ,hδ1,hδβ,hxd,_⟩ := near_delta r beta 2 2 (by linarith) hbeta hd (by norm_num)
  obtain ⟨D₀,hD₀,h⟩ := uniform_listed_embedding_repeated p hp beta hbeta phaseOK hsampling δ hδ hδ1 hδβ 1 (by norm_num)
  let D := 1+D₀*(1+C₁+C₂)^(r-1)
  refine ⟨D,by unfold D; positivity,?_⟩
  intro n hn w hw hw1
  let T := ∑ i, (w i)^(2*r/(r-1))
  have hT : 0≤T := sum_nonneg fun i _=>Real.rpow_nonneg (hw i) _
  obtain ⟨J,l,hl,hcost,G,hV,hP⟩ := dyadic_tail_lists (K:=K) r hp hn w hw hw1
  let B := max 1 (C₁*T+C₂*(n:ℝ)^(1/(r-1)))
  have hB : 1≤B := le_max_left _ _
  have hcost' : (∑ j, (l j:ℝ)^(1/(r-1)))≤B := by
    apply hcost.trans
    refine le_trans ?_ (le_max_right 1 _)
    change C₁*T+(n:ℝ)^(1/(r-1))*C₂ ≤ C₁*T+C₂*(n:ℝ)^(1/(r-1))
    ring_nf
    exact le_rfl
  have hunit (x : Fin n→K) (hx : X p w x≤1) : listMoment r (G x)≤1 := by
    refine (hP x).trans ?_
    have hlp := Real.rpow_le_rpow (norm_nonneg _) ((le_max_left _ _).trans hx) (show 0≤r by linarith)
    change RosComplex.lp p x^p.toReal ≤ (1:ℝ)^p.toReal at hlp
    rwa [Real.one_rpow,lp_pow_general p (by linarith)] at hlp
  obtain ⟨M,hM,hMbound,hX,_⟩ := h n w J l B hB hl hcost' G hV hunit
  have hbudget := upper_budget_root r 0 C₁ C₂ (n:ℝ) 0 T hr (by exact_mod_cast hn) le_rfl hT le_rfl hC₁ hC₂
  simp only [zero_mul,zero_add,add_zero,Real.zero_rpow (show r/2≠0 by linarith)] at hbudget
  change B^(r-1) ≤ (1+C₁+C₂)^(r-1)*((n:ℝ)+T^(r-1)) at hbudget
  refine ⟨n+M,fits_increase p w hxd hX,?_⟩
  have hh := hMbound.trans (mul_le_mul_of_nonneg_left hbudget hD₀.le)
  rw [Nat.cast_add]
  change (n:ℝ)+M≤D*((n:ℝ)+T^(r-1))
  unfold D
  nlinarith [Real.rpow_nonneg hT (r-1)]

theorem endpoint_tail_upper_real (hp : 2<p.toReal) :
    ∃ D : ℝ, 0<D ∧ ∀ (n : ℕ) (hn : 0<n) (w : Fin n→ℝ),
      (∀ i, 0≤w i) → (∀ i, w i≤1) →
      ∃ N : ℕ, Fits p (K:=ℝ) w 2 N ∧
        (N:ℝ) ≤ D*((n:ℝ)+(∑ i, (w i)^(2*p.toReal/(p.toReal-1)))^(p.toReal-1)) :=
  endpoint_tail_upper p hp _ (rosGaussianRealBeta_pos _ (by linarith)) realPhase (RosenthalV48_sampling_real _ hp)
theorem endpoint_tail_upper_complex (hp : 2<p.toReal) :
    ∃ D : ℝ, 0<D ∧ ∀ (n : ℕ) (hn : 0<n) (w : Fin n→ℝ),
      (∀ i, 0≤w i) → (∀ i, w i≤1) →
      ∃ N : ℕ, Fits p (K:=ℂ) w 2 N ∧
        (N:ℝ) ≤ D*((n:ℝ)+(∑ i, (w i)^(2*p.toReal/(p.toReal-1)))^(p.toReal-1)) :=
  endpoint_tail_upper p hp _ (rosGaussianComplexBeta_pos _ (by linarith)) complexPhase (RosenthalV48_sampling_complex _ hp)

#print axioms endpoint_tail_upper_real
#print axioms endpoint_tail_upper_complex
end
end RosWeighted
