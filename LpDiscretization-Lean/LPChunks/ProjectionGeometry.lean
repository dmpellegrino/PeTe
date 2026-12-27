import LPChunks.FiniteSeparation
import LPChunks.CrossMatrixAssembly

namespace PTInterlace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M J : ℕ}

theorem dilated_moment_body (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q R L : ℝ)
    (hR : 0 < R) (hL : 0 < L) :
    (fun w : E => L • w) '' momentSublevel H Q (R^Q) =
      momentSublevel H Q ((L*R)^Q) := by
  have h (w : E) : L • w ∈ momentSublevel H Q ((L*R)^Q) ↔
      w ∈ momentSublevel H Q (R^Q) := by
    change ((∑ i, |H (L • w) i|^Q) ≤ (L*R)^Q) ↔ _
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hL,
      Real.mul_rpow hL.le (abs_nonneg _),← Finset.mul_sum,Real.mul_rpow hL.le hR.le,
      mul_le_mul_left (Real.rpow_pos_of_pos hL Q)]
    rfl
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (h w).mpr hw
  · intro hx
    have he : L • (L⁻¹ • x) = x := smul_inv_smul₀ hL.ne' _
    exact ⟨_,(h _).mp (he.symm ▸ hx : L • (L⁻¹ • x) ∈ _),he⟩

theorem interlace_test_exponents (q : ℝ) (hq : 2 ≤ q) (hJ : 0 < J)
    (m : Fin (2*J)) :
    q < interlaceLevelExponent q J m ∧
    1/(8*q*(J:ℝ)) ≤ 1/q-1/interlaceLevelExponent q J m := by
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hj0 : 0 < (J:ℝ) := by linarith
  have hq0 : 0 < q := by linarith
  have hm : (m.val : ℝ) < 2*(J:ℝ) := by exact_mod_cast m.isLt
  have hd : 0 < 4*(J:ℝ)-m.val := by linarith
  have hm0 : 0 ≤ (m.val : ℝ) := by positivity
  unfold interlaceLevelExponent
  constructor
  · apply (lt_div_iff₀ hd).mpr
    nlinarith [mul_pos hq0 hj0,mul_nonneg hq0.le hm0]
  · rw [one_div_div]
    rw [le_sub_iff_add_le,← add_div]
    apply (div_le_div_iff₀ (by positivity) hq0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hj hq0.le,mul_nonneg hq0.le hm0]

theorem projection_means_geometry (a : E) (v : Fin (2*J) → E) (ha : ‖a‖ ≤ 1)
    (H : E →ₗ[ℝ] (Fin M → ℝ)) (q R L e : ℝ)
    (hq : 2 ≤ q) (hJ : 0 < J) (hR : 0 < R) (hL : 0 < L)
    (he : 1/(4*L) ≤ e)
    (hv : ∀ m, v m ∈ momentSublevel H (interlaceLevelExponent q J m)
      ((2^m.val*L*R)^(interlaceLevelExponent q J m)))
    (hm : ∀ m, ‖a-v m‖ = ⨅ w : momentSublevel H (interlaceLevelExponent q J m)
      ((2^m.val*L*R)^(interlaceLevelExponent q J m)), ‖a-(w : E)‖) :
    let U := (1/(J:ℝ)) • (∑ j : Fin J, v (interlaceEvenLevel j))
    let V := (1/(J:ℝ)) • (∑ j : Fin J, v (interlaceOddLevel j))
    ‖(1/2:ℝ) • (U-V)‖ ≤ Real.sqrt 3/(2*(J:ℝ)) ∧
    ∀ y : E, (∑ i, |H y i|^q) ≤ R^q → |⟪a,y⟫-⟪(1/2:ℝ) • (U+V),y⟫| ≤ e := by
  intro U V
  let Q := interlaceLevelExponent q J
  let T := fun n : ℕ => (2:ℝ)^n*L
  let K := fun m => momentSublevel H (Q m) (R^(Q m))
  have hQ (m) : 0 < Q m := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2)
    (interlace_level_lower_bound q J hq hJ m)
  have ht (m) : 0 < T m := by unfold T; positivity
  have hmono : Monotone K := by
    intro k m h
    rcases h.eq_or_lt with h|h
    · exact h ▸ Set.Subset.rfl
    · intro x hx
      exact finite_power_budget_mono (H x) (Q k) (Q m) R (hQ k)
        (interlace_level_arithmetic q J hq hJ k m h).2.2.1.le hR hx
  have hsym (m) (x : E) (hx : x ∈ K m) : -x ∈ K m := by
    simpa [K,momentSublevel] using hx
  have hz (m) : (0:E) ∈ K m := by
    simp [K,momentSublevel,Real.zero_rpow (hQ m).ne',(Real.rpow_pos_of_pos hR (Q m)).le]
  let C := fun m : Fin (2*J) => (fun w : E => T m.val • w) '' K m
  have hc (m) : Convex ℝ (C m) := by
    unfold C K
    rw [dilated_moment_body H _ _ _ hR (ht _)]
    exact momentSublevel_convex _ _ _ (le_trans (by norm_num : (1:ℝ) ≤ 2)
      (interlace_level_lower_bound q J hq hJ m))
  have hv' (m) : v m ∈ C m := by
    unfold C K
    rw [dilated_moment_body H _ _ _ hR (ht _)]
    exact hv m
  have hm' (m) : ‖a-v m‖ = ⨅ w : C m, ‖a-(w : E)‖ := by
    unfold C K
    rw [dilated_moment_body H _ _ _ hR (ht _)]
    exact hm m
  constructor
  · exact finite_projection_separation hJ K T a v ha ht
      (fun m => by simp only [T,pow_succ]; ring) hmono hsym hz hc hv' hm'
  intro y hy
  change |⟪a,y⟫ - ⟪(1/2 : ℝ) •
    ((1/(J:ℝ)) • (∑ j : Fin J, v ⟨2*j.val,by omega⟩) +
     (1/(J:ℝ)) • (∑ j : Fin J, v ⟨2*j.val+1,by omega⟩)),y⟫| ≤ e
  have hp := parity_test_mean v y
  dsimp only at hp
  rw [hp]
  apply full_mean_test_error (by omega)
  intro m
  have hy' : y ∈ K m := finite_power_budget_mono (H y) q (Q m) R
    (by linarith) (interlace_test_exponents q hq hJ m).1.le hR hy
  have hl : L ≤ T m.val := le_mul_of_one_le_left hL.le (one_le_pow₀ (by norm_num))
  exact (projection_test_error _ _ _ _ _ ha (ht m.val) (hc m) (hv' m) (hm' m)
    hy' (hsym _ _ hy')).trans ((one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hl (by norm_num))).trans he)

#print axioms dilated_moment_body
#print axioms interlace_test_exponents
#print axioms projection_means_geometry
end PTInterlace

