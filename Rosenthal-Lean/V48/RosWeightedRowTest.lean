import RosWeightedGlobalMoment
open Finset
namespace RosWeighted
noncomputable section
variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I]

def phaseScalar (q : Fin 4) : ℂ := ![1,-1,-Complex.I,Complex.I] q

theorem phaseScalar_norm (q : Fin 4) : ‖phaseScalar q‖ = 1 := by
  fin_cases q <;> simp [phaseScalar]

theorem phaseProjection_eq (z : ℂ) (q : Fin 4) :
    phaseProjection z q = (phaseScalar q*z).re := by
  fin_cases q <;> simp [phaseProjection,phaseScalar,Complex.mul_re]

abbrev PhaseSpace (I X : Type) := (I → Equiv.Perm X) × (I × X → Fin 4)

def phaseRow (v : I → X → ℂ) (ω : PhaseSpace I X) (s : X) : ℂ :=
  ∑ i, phaseScalar (ω.2 (i,s))*v i (ω.1 i s)

def rowTest (v : I → X → ℂ) (S : Finset X) (theta : ↥S → Fin 4)
    (b : ℝ) (ω : PhaseSpace I X) : ℝ :=
  ∑ s : ↥S, b*phaseProjection (phaseRow v ω s.val) (theta s)

theorem global_row_mgf (S : Finset X) (v : I → X → ℂ)
    (b : ℝ) (hb : 0 ≤ b) (hsmall : ∀ i x, b*‖v i x‖ ≤ 1)
    (hmass : (∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ)) ≤ 1)
    (theta : ↥S → Fin 4) :
    (∑ ω : PhaseSpace I X, Real.exp (rowTest v S theta b ω)) /
        (Fintype.card (PhaseSpace I X):ℝ) ≤ Real.exp (S.card * b^2) := by
  classical
  let T := fun s : X => if hs : s ∈ S then theta ⟨s,hs⟩ else 0
  let u := fun (i : I) (s x : X) (q : Fin 4) =>
    phaseProjection ((b:ℂ)*phaseScalar (T s)*v i x) q
  have h := global_phase_mgf (Q := Fin 4) S (fun i x => ‖v i x‖^2)
    (fun _ _ => sq_nonneg _) (b^2) (sq_nonneg _) hmass u (by
      intro i s x
      have hn : ‖(b:ℂ)*phaseScalar (T s)*v i x‖ = b*‖v i x‖ := by
        simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,phaseScalar_norm]
      have hh := phaseProjection_avg ((b:ℂ)*phaseScalar (T s)*v i x)
        (by rw [hn]; exact hsmall i x)
      simp only [Fintype.card_fin,Nat.cast_ofNat]
      dsimp [u]
      rw [hn,mul_pow] at hh
      exact hh)
  have he (ω : PhaseSpace I X) :
      (∑ t : I × X, if t.2 ∈ S then u t.1 t.2 (ω.1 t.1 t.2) (ω.2 t) else 0) =
        rowTest v S theta b ω := by
    rw [← univ_product_univ,sum_product,sum_comm]
    unfold rowTest
    calc
      (∑ x : X, ∑ i : I, if x ∈ S then u i x (ω.1 i x) (ω.2 (i,x)) else 0) =
        ∑ x ∈ S, ∑ i : I, u i x (ω.1 i x) (ω.2 (i,x)) := by
          have hS : S = univ.filter (fun x : X => x ∈ S) := by ext x; simp
          conv_rhs => rw [hS,sum_filter]
          apply sum_congr rfl
          intro x hx
          by_cases hxs : x ∈ S <;> simp [hxs]
      _ = _ := by
        rw [← sum_coe_sort]
        apply sum_congr rfl
        intro x hx
        simp only [u,T,dif_pos x.property,phaseProjection_eq,phaseRow]
        rw [Finset.mul_sum,Complex.re_sum,Finset.mul_sum]
        apply sum_congr rfl
        intro i hi
        simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
        ring
  simp_rw [he] at h
  exact h

#print axioms global_row_mgf
end
end RosWeighted
