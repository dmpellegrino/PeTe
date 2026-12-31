import RosWeightedTailComplex
open Finset
namespace RosWeighted
noncomputable section

def phasePair : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun q := ![(0,0),(1,0),(1,1),(0,1)] q
  invFun q := if q.2 = 0 then (if q.1 = 0 then 0 else 1) else (if q.1 = 0 then 3 else 2)
  left_inv q := by fin_cases q <;> decide
  right_inv q := by obtain ⟨a,b⟩ := q; fin_cases a <;> fin_cases b <;> decide

def realSign (q : Fin 2) : ℝ := if q = 0 then 1 else -1

theorem realSign_eq (q : Fin 4) : realSign (phasePair q).1 =
    (phaseScalar q).re+(phaseScalar q).im := by
  fin_cases q <;> norm_num [realSign,phasePair,phaseScalar]

abbrev RealPhaseSpace (I X : Type) := (I → Equiv.Perm X) × (I × X → Fin 2)

def phaseSplit (I X : Type) : PhaseSpace I X ≃ RealPhaseSpace I X × (I × X → Fin 2) where
  toFun ω := ((ω.1,fun t => (phasePair (ω.2 t)).1),fun t => (phasePair (ω.2 t)).2)
  invFun ω := (ω.1.1,fun t => phasePair.symm (ω.1.2 t,ω.2 t))
  left_inv ω := by
    rcases ω with ⟨π,q⟩
    change (π, fun t => phasePair.symm (phasePair (q t))) = (π,q)
    simp
  right_inv ω := by
    rcases ω with ⟨⟨π,q⟩,a⟩
    simp only [Equiv.apply_symm_apply]

variable {I X : Type} [Fintype I] [Fintype X]

def realPhaseRow (v : I → X → ℝ) (ω : RealPhaseSpace I X) (s : X) : ℝ :=
  ∑ i, realSign (ω.2 (i,s))*v i (ω.1 i s)

theorem realPhaseRow_projection (v : I → X → ℝ) (ω : PhaseSpace I X) (s : X) :
    realPhaseRow v (phaseSplit I X ω).1 s =
      (phaseRow (fun i x => (v i x:ℂ)) ω s).re+
        (phaseRow (fun i x => (v i x:ℂ)) ω s).im := by
  unfold realPhaseRow phaseRow
  rw [Complex.re_sum,Complex.im_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  change realSign (phasePair (ω.2 (i,s))).1 * v i (ω.1 i s) = _
  rw [realSign_eq]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,zero_add,add_zero]
  ring

theorem realPhaseRow_domination (v : I → X → ℝ) (ω : PhaseSpace I X) (s : X) :
    |realPhaseRow v (phaseSplit I X ω).1 s| ≤ 2*‖phaseRow (fun i x => (v i x:ℂ)) ω s‖ := by
  rw [realPhaseRow_projection]
  let z := phaseRow (fun i x => (v i x:ℂ)) ω s
  change |z.re+z.im| ≤ 2*‖z‖
  exact (abs_add_le _ _).trans (by linarith [Complex.abs_re_le_norm z,Complex.abs_im_le_norm z])

#print axioms realPhaseRow_domination
end
end RosWeighted
