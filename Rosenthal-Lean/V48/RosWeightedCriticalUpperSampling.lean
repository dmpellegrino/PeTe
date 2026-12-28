import RosWeightedListRepeatConcrete
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {n : ℕ}
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def criticalSingletonMap (w : Fin n → ℝ) :
    (Fin n → K) →ₗ[K] ((j : Fin n) → Fin ((fun _ : Fin n => 1) j) → K) where
  toFun x j _ := (w j : K)*x j
  map_add' x y := by funext j a; simp [mul_add]
  map_smul' c x := by funext j a; simp [mul_left_comm]

theorem criticalSingleton_moment (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j)
    (x : Fin n → K) (r : ℝ) :
    listMoment r (criticalSingletonMap w x) = ∑ j, (w j*‖x j‖)^r := by
  unfold listMoment
  simp [criticalSingletonMap,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (hw _)]

theorem critical_weighted_variance_unit (w : Fin n → ℝ) (x : Fin n → K)
    (hx : X p w x ≤ 1) : (∑ i, (w i*‖x i‖)^2) ≤ 1 := by
  have hh : Real.sqrt (∑ i, (w i*‖x i‖)^2) ≤ 1 := (le_max_right _ _).trans hx
  have he := Real.sq_sqrt (show 0 ≤ ∑ i, (w i*‖x i‖)^2 by exact sum_nonneg fun i _ => sq_nonneg _)
  nlinarith [Real.sqrt_nonneg (∑ i, (w i*‖x i‖)^2)]

theorem criticalSingleton_unit_p (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (x : Fin n → K) (hx : X p w x ≤ 1) :
    listMoment p.toReal (criticalSingletonMap w x) ≤ 1 := by
  rw [criticalSingleton_moment w hw]
  have hV := critical_weighted_variance_unit p w x hx
  refine le_trans (sum_le_sum fun j hj => ?_) hV
  have h0 : 0 ≤ w j*‖x j‖ := mul_nonneg (hw _) (norm_nonneg _)
  have h1 : w j*‖x j‖ ≤ 1 := by
    have hh := (single_le_sum (f := fun i => (w i*‖x i‖)^2) (fun i _ => sq_nonneg _) hj).trans hV
    nlinarith
  rw [← Real.rpow_two]
  by_cases hz : w j*‖x j‖ = 0
  · rw [hz,Real.zero_rpow (by linarith : p.toReal ≠ 0),Real.zero_rpow (by norm_num : (2:ℝ) ≠ 0)]
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne h0 (Ne.symm hz)) h1 hp.le

theorem critical_sampling_approx (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (beta : ℝ) (hbeta : 0 < beta) (phaseOK : K → Prop)
    (hsampling : SamplingApproximation p.toReal beta phaseOK) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ S : (Fin n → K) →ₗ[K] (Fin M → K), ∀ x,
      |RosComplex.lp p (S x)^p.toReal-(∑ i, (w i*‖x i‖)^2)^(p.toReal/2)| ≤
        ε*(X p w x)^p.toReal := by
  let δ := min (1/2:ℝ) (ε*beta)
  have hδ : 0 < δ := lt_min (by norm_num) (mul_pos hε hbeta)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨c,hc,hc1,h⟩ := hsampling δ hδ hδ1
  obtain ⟨L,hL,hLC⟩ := choose_repetition hp (show (0:ℝ) ≤ 1 by norm_num) hc
  let G : (Fin n → K) →ₗ[K] ((j : Fin n) → Fin ((fun _ : Fin n => 1) j) → K) :=
    criticalSingletonMap w
  obtain ⟨J,l,hmono,hll,hbudget,G',hV',hP'⟩ := repeated_list_map p.toReal L hL G
  have hlone (j : Fin J) : l j = 1 := by
    obtain ⟨i,hi⟩ := hll j
    exact hi
  let B := max 1 (∑ j, (l j:ℝ)^(1/(p.toReal-1)))
  obtain ⟨M,hM,hd,hm,hMB⟩ := choose_sample_size hp (le_max_left 1 _) hc hc1 l
    (fun j => ⟨0,by rw [hlone]; simp⟩) (le_max_right 1 _)
  obtain ⟨A,hphase,hA⟩ := h J M l hM (fun j => by rw [hlone]; norm_num) hd hmono hm
  have hunit (x : Fin n → K) (hx : X p w x ≤ 1) :
      |sampleMoment p.toReal A (G' x)-beta*(listMoment 2 (G' x))^(p.toReal/2)| ≤ δ := by
    apply hA
    · rw [hV',show listMoment 2 (G x) = ∑ i, (w i*‖x i‖)^2 by
        rw [criticalSingleton_moment w hw,]; simp [Real.rpow_two]]
      exact critical_weighted_variance_unit p w x hx
    · rw [hP']
      exact (mul_le_mul_of_nonneg_left (criticalSingleton_unit_p p hp w hw x hx)
        (Real.rpow_nonneg (Nat.cast_nonneg L) _)).trans hLC
  have herr := sample_homogeneous_error p hp w A G' beta δ hδ.le hunit
  obtain ⟨S,hS⟩ := sample_scaled_linear p hp hM beta hbeta A G'
  refine ⟨M,hM,S,?_⟩
  intro x
  have hV : listMoment 2 (G' x) = ∑ i, (w i*‖x i‖)^2 := by
    rw [hV']; simp [G,criticalSingleton_moment w hw,Real.rpow_two]
  rw [hS,← hV]
  have he : sampleMoment p.toReal A (G' x)/beta-listMoment 2 (G' x)^(p.toReal/2) =
      (sampleMoment p.toReal A (G' x)-beta*listMoment 2 (G' x)^(p.toReal/2))/beta := by field_simp
  rw [he,abs_div,abs_of_pos hbeta]
  refine (div_le_div_of_nonneg_right (herr x) hbeta.le).trans ?_
  rw [show δ * X p w x ^ p.toReal / beta = X p w x ^ p.toReal * (δ / beta) by ring, mul_comm ε]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hbeta).2 (min_le_right _ _))
    (Real.rpow_nonneg (X_nonneg p w x) _)

#print axioms critical_sampling_approx
end
end RosWeighted
