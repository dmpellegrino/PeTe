import FarmerJohnson.GrothSupremum

/-! Exact scalar clipping and vector-error decomposition estimates used
in the elementary real Grothendieck inequality. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.GrothProof
open GrothTrace
variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]

theorem scalarBilinear_cap (A : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ)
    (c : ℝ) (hc : 0<c) (hu : ∀ i, |u i|≤c) (hv : ∀ j, |v j|≤c) :
    |matrixBilinear A u v| ≤ c^2*signBilinearNorm A := by
  have h := bilinear_abs_le_signNorm A (fun i => u i/c) (fun j => v j/c)
    (fun i => by
      rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
      exact hu i)
    (fun j => by
      rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
      exact hv j)
  have he : matrixBilinear A u v =
      c^2*matrixBilinear A (fun i => u i/c) (fun j => v j/c) := by
    unfold matrixBilinear
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg c)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg c)

theorem vectorBilinear_cap [Nonempty D] (A : Matrix I J ℝ) (u : I → D → ℝ) (v : J → D → ℝ)
    (hu : ∀ i k, |u i k|≤8/Real.sqrt (Fintype.card D:ℝ))
    (hv : ∀ j k, |v j k|≤8/Real.sqrt (Fintype.card D:ℝ)) :
    |vectorBilinear A u v| ≤ 64*signBilinearNorm A := by
  have hD : (0:ℝ)<Fintype.card D := by exact_mod_cast Fintype.card_pos
  let c := 8/Real.sqrt (Fintype.card D:ℝ)
  have hc : 0<c := div_pos (by norm_num) (Real.sqrt_pos.mpr hD)
  rw [vectorBilinear_scalarSum]
  calc
    _ ≤ ∑ k : D, |matrixBilinear A (fun i => u i k) (fun j => v j k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : D, c^2*signBilinearNorm A :=
      Finset.sum_le_sum fun k _ => scalarBilinear_cap A _ _ c hc (fun i => hu i k) (fun j => hv j k)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold c
      rw [div_pow,Real.sq_sqrt hD.le]
      have he : (Fintype.card D:ℝ)*((8:ℝ)^2/(Fintype.card D:ℝ)) = 64 := by
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ hD.ne']
        norm_num
      rw [← mul_assoc,he]

/-- The two quarter-norm error terms, and the bounded scalar part,
yield a one-step inequality uniform in the original rank. -/
theorem rounded_vector_bound [Nonempty D] (A : Matrix I J ℝ)
    (u cu eu : I → D → ℝ) (v cv ev : J → D → ℝ)
    (hue : ∀ i k, u i k=cu i k+eu i k)
    (hve : ∀ j k, v j k=cv j k+ev j k)
    (hv : ∀ j, sqNorm (v j)≤1) (hcu : ∀ i, sqNorm (cu i)≤1)
    (heu : ∀ i, sqNorm (eu i)≤1/16) (hev : ∀ j, sqNorm (ev j)≤1/16)
    (hcapu : ∀ i k, |cu i k|≤8/Real.sqrt (Fintype.card D:ℝ))
    (hcapv : ∀ j k, |cv j k|≤8/Real.sqrt (Fintype.card D:ℝ)) :
    |vectorBilinear A u v|≤64*signBilinearNorm A+vectorNorm A/2 := by
  have he : vectorBilinear A u v =
      vectorBilinear A cu cv+vectorBilinear A cu ev+vectorBilinear A eu v := by
    have hu : u = (fun i k => cu i k+eu i k) := by funext i k; exact hue i k
    have hv' : v = (fun j k => cv j k+ev j k) := by funext j k; exact hve j k
    calc
      _ = vectorBilinear A cu v + vectorBilinear A eu v := by
        conv_lhs => rw [hu]
        rw [vectorBilinear_add_left]
      _ = _ := by
        congr 1
        conv_lhs => rw [hv']
        rw [vectorBilinear_add_right]
  rw [he]
  calc
    _ ≤ |vectorBilinear A cu cv+vectorBilinear A cu ev|+|vectorBilinear A eu v| := abs_add_le _ _
    _ ≤ |vectorBilinear A cu cv|+|vectorBilinear A cu ev|+|vectorBilinear A eu v| :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := by
      linarith [vectorBilinear_cap A cu cv hcapu hcapv,
        small_right A cu ev hcu hev, small_left A eu v heu hv]

end FarmerJohnson.GrothProof

#print axioms FarmerJohnson.GrothProof.scalarBilinear_cap
#print axioms FarmerJohnson.GrothProof.vectorBilinear_cap
#print axioms FarmerJohnson.GrothProof.rounded_vector_bound
