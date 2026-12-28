import FarmerJohnson.ZZCubeRademacherMean

/-! Completion of the translation-invariant estimate: restrict the
uniform cube to the flipped coordinates and apply the sharp finite
Rademacher bound. -/

noncomputable section
open scoped BigOperators
namespace FarmerJohnson.CubeInvariant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_sign_subtype (s : Finset ι) (v : Cube ι) :
    (∑ i ∈ s, sign (v i)) = ∑ i : s, sign (v i.val) :=
  Finset.sum_subtype s (fun _ => Iff.rfl) _

/-- The unnormalized scalar lower bound for an arbitrary set of flips. -/
theorem signTest_moment_lower (s : Finset ι) :
    (Fintype.card (Cube ι):ℝ)*Real.sqrt ((s.card:ℝ)/2) ≤
      ∑ v : Cube ι, |signTest v-signTest (flip s v)| := by
  classical
  let C := {i : ι // i ∉ s}
  let E := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ s) (fun _ => Bool)
  let B := s.equivFin.arrowCongr (Equiv.refl Bool)
  have hB : ∀ v : Cube s, (∑ i : s, sign (v i)) =
      ∑ j : Fin s.card, sign (B v j) := by
    intro v
    apply Fintype.sum_equiv s.equivFin
    intro i
    simp [B, Equiv.arrowCongr_apply]
  have hs : (∑ v : Cube ι, |∑ i ∈ s, sign (v i)|) =
      (Fintype.card (Cube C):ℝ) * ∑ w : Cube (Fin s.card), |∑ j, sign (w j)| := by
    calc
      _ = ∑ x : Cube s × Cube C, |∑ i ∈ s, sign (E.symm x i)| :=
        (Equiv.sum_comp E.symm (fun v => |∑ i ∈ s, sign (v i)|)).symm
      _ = ∑ x : Cube s × Cube C, |∑ i : s, sign (x.1 i)| := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [sum_sign_subtype]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        simp [E, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
      _ = (Fintype.card (Cube C):ℝ) * ∑ x : Cube s, |∑ i : s, sign (x i)| := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.mul_sum]
      _ = _ := by
        congr 1
        apply Fintype.sum_equiv B
        intro v
        rw [hB]
  have hCard : (Fintype.card (Cube ι):ℝ) =
      (Fintype.card (Cube C):ℝ)*(2:ℝ)^s.card := by
    have h := Fintype.card_congr E
    rw [Fintype.card_prod] at h
    have hBcard : Fintype.card (Cube s) = 2^s.card := by
      rw [Fintype.card_congr B, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hBcard] at h
    exact_mod_cast (h.trans (Nat.mul_comm _ _))
  have hn : 0 < (2:ℝ)^s.card := by positivity
  have hr : (2:ℝ)^s.card * Real.sqrt ((s.card:ℝ)/2) ≤
      ∑ w : Cube (Fin s.card), |∑ j, sign (w j)| := by
    have h := rademacher_mean_bound s.card
    have h' := (le_div_iff₀ hn).mp (show Real.sqrt ((s.card:ℝ)/2) ≤
      (∑ w : Cube (Fin s.card), |∑ j, sign (w j)|)/(2:ℝ)^s.card by
      simpa [div_eq_inv_mul] using h)
    simpa only [mul_comm] using h'
  simp_rw [signTest_flip_difference]
  rw [hs,hCard,mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The full upper estimate in the article's invariant-family
proposition, with an explicit scalar contraction on the right. -/
theorem invariant_family_bound (F : Cube ι → H) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ v w, ‖F v-F w‖ ≤ L*hammingDist v w)
    (a : Finset ι → ℝ) (ha : ∀ s, 0 ≤ a s) :
    (∑ s : Finset ι, a s * ∑ v : Cube ι, ‖F v-F (flip s v)‖) ≤
      Real.sqrt 2 * L * ∑ s : Finset ι, a s * ∑ v : Cube ι,
        |signTest v-signTest (flip s v)| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  have h := cube_first_moment_le F L hL hF s
  have hl := signTest_moment_lower s
  have hroot : Real.sqrt (s.card:ℝ) = Real.sqrt 2 * Real.sqrt ((s.card:ℝ)/2) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  calc
    _ ≤ a s * ((Fintype.card (Cube ι):ℝ)*Real.sqrt (s.card:ℝ)*L) :=
      mul_le_mul_of_nonneg_left h (ha s)
    _ = Real.sqrt 2*L*(a s*((Fintype.card (Cube ι):ℝ)*Real.sqrt ((s.card:ℝ)/2))) := by
      rw [hroot]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (ha s))
      (mul_nonneg (Real.sqrt_nonneg _) hL)

/-- The genuine supremum over all real scalar Hamming contractions. -/
def invariantDenominator (a : Finset ι → ℝ) : ℝ :=
  sSup (Set.range (fun g : {g : Cube ι → ℝ //
      ∀ v w, |g v-g w| ≤ hammingDist v w} =>
    ∑ s : Finset ι, a s * ∑ v : Cube ι, |g.val v-g.val (flip s v)|))

theorem invariantDenominator_ge_signTest (a : Finset ι → ℝ) (ha : ∀ s, 0 ≤ a s) :
    (∑ s : Finset ι, a s * ∑ v : Cube ι, |signTest v-signTest (flip s v)|) ≤
      invariantDenominator a := by
  unfold invariantDenominator
  apply le_csSup
  · refine ⟨∑ s : Finset ι, a s * ∑ v : Cube ι, hammingDist v (flip s v), ?_⟩
    rintro _ ⟨g,rfl⟩
    apply Finset.sum_le_sum
    intro s hs
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun v _ => g.property v (flip s v))) (ha s)
  · exact ⟨⟨signTest, signTest_contraction⟩, rfl⟩

/-- The article's upper bound involving the actual supremum. All sums
have been multiplied by the common cube cardinality. -/
theorem invariant_family_sup_bound (F : Cube ι → H) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ v w, ‖F v-F w‖ ≤ L*hammingDist v w)
    (a : Finset ι → ℝ) (ha : ∀ s, 0 ≤ a s) :
    (∑ s : Finset ι, a s * ∑ v : Cube ι, ‖F v-F (flip s v)‖) ≤
      Real.sqrt 2*L*invariantDenominator a :=
  (invariant_family_bound F L hL hF a ha).trans
    (mul_le_mul_of_nonneg_left (invariantDenominator_ge_signTest a ha)
      (mul_nonneg (Real.sqrt_nonneg _) hL))

end FarmerJohnson.CubeInvariant
end

#print axioms FarmerJohnson.CubeInvariant.signTest_moment_lower
#print axioms FarmerJohnson.CubeInvariant.invariant_family_bound

#print axioms FarmerJohnson.CubeInvariant.invariant_family_sup_bound
