import IsometryC
namespace TypicalBH
open Radial MeasureTheory
noncomputable section
variable {n : ℕ} (Λ : Finset (Fin n → ℕ))

def processLp (b : ↥Λ → ℂ) : Lp ℂ 2 (gaussian (Coeff Λ)) :=
  (linearMemC Λ b).toLp _

theorem continuousProcessLp : Continuous (processLp Λ) := by
  let F : (↥Λ → ℂ) →ₗ[ℂ] Lp ℂ 2 (gaussian (Coeff Λ)) :=
    { toFun := processLp Λ
      map_add' := by
        intro b c
        unfold processLp
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards with a
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro t b
        simp only [RingHom.id_apply, processLp]
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards with a
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _) }
  exact F.continuous_of_finiteDimensional

#print axioms continuousProcessLp
end
end TypicalBH

