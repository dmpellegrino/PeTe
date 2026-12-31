import RosWeightedEndpointQuantitative
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] [InnerProductSpace ℝ K]
variable (p : ℝ≥0∞) [Fact (1≤p)]

theorem endpoint_quantitative_fits (hp : 2<p.toReal) :
    ∃ C : ℝ, 0<C ∧ ∀ (t m N : ℕ) (η : ℝ), 2≤t →
    (t:ℝ)^(p.toReal/2+2)≤m → 0≤η → η≤1 →
    2*C≤(t:ℝ)^(p.toReal/2-1) →
    Fits p (K:=K) (fun _ : Fin (t*m) => (m:ℝ)^(-(1/2-1/p.toReal))) ((2+η)^(1/p.toReal)) N →
    ((t:ℝ)*m)*((t:ℝ)^(p.toReal/2-1))^2 ≤
      max (16*C^2) (4*C)*(η+((t:ℝ)^(p.toReal/2-1))⁻¹)*N := by
  obtain ⟨C,hC,hq⟩ := endpoint_quantitative (K:=K) p.toReal hp
  refine ⟨C,hC,?_⟩
  intro t m N η ht hm hη hη1 hlarge hf
  let w := (m:ℝ)^(-(1/2-1/p.toReal))
  let D := (2+η)^(1/p.toReal)
  have hw : 0≤w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hD : 0≤D := Real.rpow_nonneg (by linarith) _
  have hp0 : 0<p.toReal := by linarith
  obtain ⟨T,hT⟩ := endpoint_normalize_fits p hp w D hw hD hf
  have hDp : D^p.toReal=2+η := by
    unfold D
    rw [← Real.rpow_mul (by linarith : 0≤2+η),show 1/p.toReal*p.toReal=1 by field_simp,Real.rpow_one]
  rw [hDp] at hT
  exact hq t m N η ht hm hη hη1 hlarge T hT

/-- The ceiling choice m ≍ t^(p/2+2) gives B ≍ n^((p-2)/(p+6)). -/
theorem endpoint_quantitative_scale (r t m : ℝ) (hr : 2<r) (ht : 2≤t)
    (hm : t^(r/2+2)≤m) (hm' : m≤2*t^(r/2+2)) :
    t^(r/2-1) ≤ (t*m)^((r-2)/(r+6)) ∧
    (t*m)^((r-2)/(r+6)) ≤ 2^((r-2)/(r+6))*t^(r/2-1) := by
  have ht0 : 0<t := by linarith
  have hm0 : 0<m := (Real.rpow_pos_of_pos ht0 _).trans_le hm
  let α := (r-2)/(r+6)
  have hα : 0≤α := by unfold α; exact div_nonneg (by linarith) (by linarith)
  have he : t*t^(r/2+2)=t^(r/2+3) := by
    calc
      _=t^(1:ℝ)*t^(r/2+2) := by rw [Real.rpow_one]
      _=_ := by rw [← Real.rpow_add ht0,show 1+(r/2+2)=r/2+3 by ring]
  have hPow : (t^(r/2+3))^α=t^(r/2-1) := by
    rw [← Real.rpow_mul ht0.le]
    congr 1
    unfold α
    field_simp
    <;> ring
  change t^(r/2-1) ≤ (t*m)^α ∧ (t*m)^α ≤ 2^α*t^(r/2-1)
  constructor
  · rw [← hPow,← he]
    exact Real.rpow_le_rpow (mul_nonneg ht0.le (Real.rpow_nonneg ht0.le _)) (mul_le_mul_of_nonneg_left hm ht0.le) hα
  · have h := mul_le_mul_of_nonneg_left hm' ht0.le
    rw [show t*(2*t^(r/2+2))=2*(t*t^(r/2+2)) by ring,he] at h
    refine (Real.rpow_le_rpow (mul_nonneg ht0.le hm0.le) h hα).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht0.le _),hPow]

#print axioms endpoint_quantitative_fits
#print axioms endpoint_quantitative_scale
end
end RosWeighted
