import Qudit_V10_WordTrace
open scoped BigOperators InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace QuditVacuumClosure
open Classical QuditWordTrace QuditLemma61
noncomputable section
variable {A ν : Type*}
local notation "F" => lp (fun _ : ν → Word A => ℂ) 2
local notation "B" => (F →L[ℂ] F)
theorem vacuumState_norm_le (T : B) : ‖vacuumState T‖ ≤ ‖T‖ := by
  unfold vacuumState
  calc
    _ ≤ ‖e (vac : ν → Word A)‖ * ‖T (e vac)‖ := norm_inner_le_norm _ _
    _ ≤ ‖T‖ := by
      simp only [norm_e, one_mul]
      simpa only [norm_e, mul_one] using T.le_opNorm (e vac)
def vacuumContinuous : B →L[ℂ] ℂ :=
  (vacuumLinear : B →ₗ[ℂ] ℂ).mkContinuous 1 (fun T => by
    simpa only [one_mul] using vacuumState_norm_le T)
theorem vacuumContinuous_apply (T : B) : vacuumContinuous T = vacuumState T := rfl
theorem vacuum_normalized : vacuumState (1 : B) = 1 := by
  unfold vacuumState
  change ⟪e (vac : ν → Word A), e vac⟫_ℂ = 1
  simp [e_inner]
theorem vacuum_star_mul (T : B) :
    (vacuumState (T† ∘L T)).re = ‖T (e (vac : ν → Word A))‖ ^ 2 := by
  unfold vacuumState
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _
def polys : Set B :=
  {T | ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → List (ν → Option A)),
    T = wordPolynomial Finset.univ c w}
theorem vacuum_polys_cyclic {X Y : B} (hX : X ∈ polys) (hY : Y ∈ polys) :
    vacuumContinuous (X * Y) = vacuumContinuous (Y * X) := by
  obtain ⟨n,c,w,rfl⟩ := hX
  obtain ⟨m,d,z,rfl⟩ := hY
  exact vacuumLinear_cyclic_polynomials _ _ _ _ _ _
theorem vacuum_closure_cyclic {X Y : B} (hX : X ∈ closure polys) (hY : Y ∈ closure polys) :
    vacuumContinuous (X * Y) = vacuumContinuous (Y * X) := by
  have hs (P : B) (hP : P ∈ polys) :
      ∀ Z ∈ closure polys, vacuumContinuous (P * Z) = vacuumContinuous (Z * P) := by
    intro Z hZ
    have hc : IsClosed {Z : B | vacuumContinuous (P * Z) = vacuumContinuous (Z * P)} :=
      by
        apply isClosed_eq <;> fun_prop
    exact closure_minimal (fun _ h => vacuum_polys_cyclic hP h) hc hZ
  have hc : IsClosed {Z : B | vacuumContinuous (Z * Y) = vacuumContinuous (Y * Z)} :=
    by
      apply isClosed_eq <;> fun_prop
  exact closure_minimal (fun P hP => hs P hP Y hY) hc hX
end
end QuditVacuumClosure
#print axioms QuditVacuumClosure.vacuumState_norm_le
#print axioms QuditVacuumClosure.vacuum_star_mul
#print axioms QuditVacuumClosure.vacuum_closure_cyclic
