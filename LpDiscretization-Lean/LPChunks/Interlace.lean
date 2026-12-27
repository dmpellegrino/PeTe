import LPChunks.UnitInterlace

namespace PTInterlace
open scoped RealInnerProductSpace

theorem scaled_power_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) (p t A B : ℝ)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (ha : 0 ≤ A) (hle : t*A ≤ B)
    (hx : (∑ i, |x i|^p) ≤ A^p) : (∑ i, |t*x i|^p) ≤ B^p := by
  simp only [abs_mul, abs_of_nonneg ht, Real.mul_rpow ht (abs_nonneg _), ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg ht _)).trans
    ((Real.mul_rpow ht ha).symm.le.trans (Real.rpow_le_rpow (mul_nonneg ht ha) hle hp))

variable {M J d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Interlaced projections for positive row counts, with occurrence-indexed sums. -/
theorem interlace (a : Fin M → E) (s : ℝ) (ha : ∀ i, ‖a i‖ ≤ s)
    (hM : 0 < M) (hJ : 0 < J) (q R u ω : ℝ) (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hu : 0 < u) (hus : u ≤ s) (hs1 : s ≤ 1) (hw : 0 < ω) (hw1 : ω ≤ 1/2) :
    let L := max 2 (s^2/(4*u))
    let T := 2^(2*J-1)*L
    let r := 8*q*(J:ℝ)
    let P := 40*(J:ℝ)*ω^(-2:ℝ)*T*R
    ∃ (I : Finset (Fin M)) (B : Fin M → Fin M → ℝ) (D : Fin M → E),
      (1-ω)*(M:ℝ) ≤ (I.card:ℝ) ∧
      (∀ i j, B i j = B j i) ∧ (∀ i j, |B i j| ≤ s^2) ∧
      (∀ i, ‖D i‖ ≤ Real.sqrt 3*s/(J:ℝ)) ∧
      (∀ i ∈ I, (∑ j, |if j ∈ I then B i j else 0|^r) ≤ P^r) ∧
      ∀ y : E, ‖y‖ ≤ 1 → (∑ i, |⟪a i,y⟫|^q) ≤ R^q →
        ∃ (n : ℕ) (i : ℕ → Fin M) (c : ℕ → ℝ) (v : E),
          (∀ k, i k ∈ I) ∧ (n:ℝ) ≤ s^2/u^2 ∧
          (∑ k ∈ Finset.range n, (c k)^2) ≤ 1/s^2 ∧
          (∑ k ∈ Finset.range n, |c k|) ≤ 1/u ∧ ‖v‖ ≤ 1 ∧
          (∑ j, |if j ∈ I then ⟪D j,v⟫ else 0|^(2*r)) ≤ (4*P/u)^(2*r) ∧
          ∀ j ∈ I, |⟪a j,y⟫-(∑ k ∈ Finset.range n, c k*B j (i k))-⟪D j,v⟫| ≤ 5*u/2 := by
  intro L T r P
  have hs : 0 < s := hu.trans_le hus
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have hr : 0 < r := by unfold r; positivity
  let e := u/s
  let F := max 2 (1/(4*e))
  let Z := 40*(J:ℝ)*ω^(-2:ℝ)*(2^(2*J-1)*F)*(R/s)
  have he : 0 < e := div_pos hu hs
  have hf : 0 < F := lt_max_of_lt_left (by norm_num)
  have hz : 0 < Z := by unfold Z; positivity
  have hF : s*F ≤ L := by
    unfold F
    rw [mul_max_of_nonneg _ _ hs.le]
    refine max_le ((show s*2 ≤ 2 by linarith).trans (le_max_left _ _)) ?_
    exact (show s*(1/(4*e)) = s^2/(4*u) by unfold e; field_simp; ring).le.trans (le_max_right _ _)
  have hZ : s^2*Z ≤ P := by
    calc
      _ = 40*(J:ℝ)*ω^(-2:ℝ)*(2^(2*J-1)*(s*F))*R := by unfold Z; field_simp; ring
      _ ≤ P := by unfold P T; gcongr
  have hnorm (i) : ‖s⁻¹ • a i‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹),inv_mul_le_iff₀ hs,mul_one]
    exact ha i
  obtain ⟨I,B,D,hI,hB,habs,hD,hrow,htest⟩ :=
    interlace_unit _ hnorm hM hJ q (R/s) e ω hq ((one_le_div hs).mpr (hs1.trans hR))
      he ((div_le_one hs).mpr hus) hw hw1
  refine ⟨I,fun i j => s^2*B i j,fun i => s • D i,hI,fun i j => congrArg (s^2 * ·) (hB i j),?_,?_,?_,?_⟩
  · intro i j
    rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
    exact mul_le_of_le_one_right (sq_nonneg s) (habs i j)
  · intro i
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    exact (mul_le_mul_of_nonneg_left (hD i) hs.le).trans_eq (by ring)
  · intro i hi
    simpa only [mul_ite,mul_zero] using scaled_power_sum _ r _ Z P hr.le
      (sq_nonneg s) hz.le hZ (hrow i hi)
  intro y hy htesty
  have htesty' : (∑ i, |⟪s⁻¹ • a i,y⟫|^q) ≤ (R/s)^q := by
    simp only [real_inner_smul_left]
    exact scaled_power_sum _ _ _ _ _ hq0.le (by positivity) hR0.le (by rw [inv_mul_eq_div]) htesty
  obtain ⟨n,i,c,v,hi,hn,hc,hl,hv,hm,herr⟩ := htest y hy htesty'
  refine ⟨n,i,fun k => c k/s,v,hi,?_,?_,?_,hv,?_,?_⟩
  · rw [show e = u/s from rfl, div_pow, ← mul_div_assoc] at hn
    exact (le_div_iff₀ (by positivity : 0 < u^2)).mpr
      ((div_le_one (by positivity : 0 < s^2)).mp hn)
  · simp only [div_pow,← Finset.sum_div]
    exact div_le_div_of_nonneg_right hc (sq_nonneg s)
  · simp only [abs_div,abs_of_pos hs,← Finset.sum_div]
    exact (div_le_div_of_nonneg_right hl hs.le).trans_eq (by unfold e; field_simp; ring)
  · have hscale : s*(4*(Z/e)) ≤ 4*P/u := by
      calc
        _ = 4*(s^2*Z)/u := by unfold e; field_simp; ring
        _ ≤ _ := by gcongr
    simpa only [real_inner_smul_left,mul_ite,mul_zero] using
      scaled_power_sum _ (2*r) s (4*(Z/e)) (4*P/u) (by positivity) hs.le
        (by positivity) hscale hm
  intro j hj
  have h := mul_le_mul_of_nonneg_left (herr j hj) hs.le
  rw [← abs_of_pos hs,← abs_mul] at h
  rw [abs_of_pos hs] at h
  simp only [real_inner_smul_left] at h ⊢
  rw [mul_sub,mul_sub,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,Finset.mul_sum] at h
  have hterm (k) : c k/s*(s^2*B j (i k)) = s*(c k*B j (i k)) := by field_simp; ring
  simp_rw [hterm]
  exact h.trans_eq (by unfold e; field_simp; ring)

#print axioms scaled_power_sum
#print axioms interlace
end PTInterlace

