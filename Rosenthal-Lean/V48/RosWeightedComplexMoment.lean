import RosWeightedPhaseConcrete
open Finset
namespace RosWeighted
noncomputable section
variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I]

/-- The V48 small-entry exponential moment for actual complex phases.
The parameter b is R^gamma in the manuscript. -/
theorem complex_small_mgf (S : Finset X) (v : I → X → ℂ)
    (b : ℝ) (hb : 0 ≤ b) (hsmall : ∀ i x, b*‖v i x‖ ≤ 1)
    (hmass : (∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ)) ≤ 1)
    (theta : ↥S → ℂ) (htheta : ∀ s, ‖theta s‖ = 1) :
    (∑ π : I → Equiv.Perm X,
      (∑ q : I × ↥S → Fin 4, Real.exp (∑ t : I × ↥S,
        phaseProjection ((b:ℂ)*theta t.2*v t.1 (π t.1 t.2.val)) (q t))) /
        (Fintype.card (I × ↥S → Fin 4):ℝ)) /
      (Fintype.card (I → Equiv.Perm X):ℝ) ≤ Real.exp (S.card * b^2) := by
  refine phase_permutation_mgf (Q := Fin 4) S (fun i x => ‖v i x‖^2)
    (fun _ _ => sq_nonneg _) (b^2) (sq_nonneg _) hmass
    (fun i s x q => phaseProjection ((b:ℂ)*theta s*v i x) q) ?_
  intro i s x
  have hn : ‖(b:ℂ)*theta s*v i x‖ = b*‖v i x‖ := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,htheta,mul_one]
  have h := phaseProjection_avg ((b:ℂ)*theta s*v i x) (by rw [hn]; exact hsmall i x)
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  rw [hn,mul_pow] at h
  exact h

#print axioms complex_small_mgf
end
end RosWeighted
