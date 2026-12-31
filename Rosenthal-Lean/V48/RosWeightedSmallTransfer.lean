import RosWeightedRoundedAdmissible
open Finset
namespace RosWeighted
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

theorem inactive_round_zero (B : ℝ) (hB : 0 < B) (z : ℂ) (hz : ‖z‖ ≤ B) :
    roundComplex (2*B) z = 0 := by
  have hm := roundingPair_mem (2*B) B (by positivity) z hz
  rw [inactive_alphabet B hB,mem_singleton] at hm
  have h1 : roundingCode (2*B) z.re = 0 := congrArg Prod.fst hm
  have h2 : roundingCode (2*B) z.im = 0 := congrArg Prod.snd hm
  apply Complex.ext <;> simp [roundComplex,roundTowardZero,h1,h2]

theorem padded_round_error (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (j : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ B) :
    ‖z-roundComplex (paddedMesh R B j) z‖ ≤
      if R ≤ j then 2*B*(R/(j:ℝ))^2 else B := by
  unfold paddedMesh
  split
  · have h := roundComplex_error (B*(R/(j:ℝ))^2) (by
      have : 0 < (j:ℝ) := by linarith
      positivity) z
    linarith
  · rw [inactive_round_zero B hB z hz,sub_zero]
    exact hz

theorem mesh_error_sum (J : Finset ℕ) (R : ℕ) (B : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B) :
    ∑ j ∈ J, (if R ≤ j then 2*B*((R:ℝ)/j)^2 else B) ≤ 5*B*R := by
  classical
  let f := fun j : ℕ => if R ≤ j then 2*B*((R:ℝ)/j)^2 else B
  let K := J.sup id + R + 1
  have hJ : J ⊆ range K := by
    intro j hj
    exact mem_range.mpr (by have h := le_sup (f := id) hj; dsimp [K] at *; omega)
  have hf : ∀ j, 0 ≤ f j := by intro j; dsimp [f]; split <;> positivity
  have hRK : R < K := by dsimp [K]; omega
  have hsplit : (∑ j ∈ range K, f j) =
      (R:ℝ)*B + (2*B + ∑ j ∈ Ico (R+1) K, 2*B*((R:ℝ)/j)^2) := by
    rw [← sum_range_add_sum_Ico f (show R+1 ≤ K by omega),sum_range_succ]
    have hprefix : (∑ j ∈ range R, f j) = (R:ℝ)*B := by
      calc
        _ = ∑ j ∈ range R, B := sum_congr rfl (fun j hj => by simp [f,not_le.mpr (mem_range.mp hj)])
        _ = _ := by simp [nsmul_eq_mul]
    have hr : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    rw [hprefix,show f R = 2*B by simp [f,hr]]
    have he : ∑ j ∈ Ico (R+1) K, f j = ∑ j ∈ Ico (R+1) K, 2*B*((R:ℝ)/j)^2 :=
      sum_congr rfl (fun j hj => by simp [f,show R ≤ j by have := (mem_Ico.mp hj).1; omega])
    rw [he]
    ring
  have htail : ∑ j ∈ Ico (R+1) K, 2*B*((R:ℝ)/j)^2 ≤ 2*B*R := by
    rw [sum_Ico_eq_sum_range]
    have h := rounding_mesh_budget (R:ℝ) (2*B) (by exact_mod_cast hR) (by positivity) (K-(R+1))
    convert h using 2 <;> push_cast <;> ring
  calc
    _ ≤ ∑ j ∈ range K, f j := sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => hf j)
    _ ≤ _ := by
      rw [hsplit]
      have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
      nlinarith [mul_nonneg hB (sub_nonneg.mpr hr)]

theorem rounded_row_error (J : Finset ℕ) (R : ℕ) (hR : 0 < R) (B : ℝ) (hB : 0 < B)
    (w : ↥J → X → ℂ) (ω : PhaseSpace ↥J X) (s : X) :
    ‖phaseRow (fun i x => clipped B (w i x)) ω s -
      phaseRow (fun i x => roundComplex (paddedMesh R B i.val) (clipped B (w i x))) ω s‖ ≤ 5*B*R := by
  classical
  unfold phaseRow
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i : ↥J, ‖phaseScalar (ω.2 (i,s))*clipped B (w i (ω.1 i s)) -
          phaseScalar (ω.2 (i,s))*roundComplex (paddedMesh R B i.val) (clipped B (w i (ω.1 i s)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : ↥J, if R ≤ i.val then 2*B*((R:ℝ)/i.val)^2 else B := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,norm_mul,phaseScalar_norm,one_mul]
      have h := padded_round_error R B (by exact_mod_cast hR) hB i.val
        (clipped B (w i (ω.1 i s))) (clipped_norm_le B hB.le _).1
      exact_mod_cast h
    _ ≤ _ := by
      rw [sum_coe_sort J (fun j : ℕ => if R ≤ j then 2*B*((R:ℝ)/j)^2 else B)]
      exact mesh_error_sum J R B hR hB.le

#print axioms rounded_row_error
end
end RosWeighted
