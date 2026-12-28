import APSS_ConjectureBInterior
import APSS_SectionQOneCriterion
import APSS_TheoremBInfinityCorners

open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- none denotes infinity; some r denotes the finite exponent r. -/
abbrev APSSExtExponent := Option ℝ

def APSSValidExponent : APSSExtExponent → Prop
  | none => True
  | some p => 1 ≤ p

/-- The exact remaining external result is needed *only* in crossing interior. -/
def APSSCrossingLSRequired : APSSExtExponent → APSSExtExponent → Prop
  | some p, some q => 1 < p → p ≤ 2 → 2 ≤ q → LSFiniteCrossingUpper p q
  | _, _ => True

/-- One actual finite-section operator for all endpoint/interior choices. -/
def APSSFiniteOperator {m n : ℕ} :
    APSSExtExponent → APSSExtExponent → (Fin m → Fin n → ℝ) → ℝ
  | some p, some q, A => matrixOperator p q A
  | some p, none, A => matrixToInfinity p A
  | none, some q, A => if q=1 then matrixCubeOperator A else matrixFromInfinity q A
  | none, none, A => matrixInfinityToInfinity A

/-- APSS V68's D1+D2+L scale in the nine finite/infinite endpoint choices,
including the full ranked extra terms. -/
def APSSTheoremBScale {m n : ℕ} :
    APSSExtExponent → APSSExtExponent → (Fin m → Fin n → ℝ) → ℝ
  | some p, some q, A =>
      if q=1 then sectionQOneScale p A
      else if p=1 then
        if q<2 then theoremBPOneLowScale q A else theoremBPOneCrossScale q A
      else conjectureB_interiorScale p q A
  | some p, none, A =>
      if p=1 then 2*theoremBEntryMax A+theoremBEntryMean A
      else theoremBInfinityOutputScale p A
  | none, some q, A =>
      if q=1 then matrixDualOne 1 (fun j i=>A i j)+matrixDualOne 1 A
      else theoremBInfinityInputScale q A
  | none, none, A => theoremBPOneLowScale 1 (fun j i=>A i j)

/-- Unified theorem B for all 1≤p,q≤∞. Constants depend on the chosen
exponents only, and every finite matrix has nonempty dimensions. The
remaining LS theorem is an explicit proposition parameter, not an axiom. -/
theorem theoremB_all_exponents (p q : APSSExtExponent)
    (hp : APSSValidExponent p) (hq : APSSValidExponent q)
    (hLS : APSSCrossingLSRequired p q) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (A : Fin m → Fin n → ℝ),
      c*APSSTheoremBScale p q A ≤
        (∫ z, APSSFiniteOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
      (∫ z, APSSFiniteOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
        C*APSSTheoremBScale p q A := by
  cases p with
  | none =>
    cases q with
    | none =>
      exact ⟨theoremBLowerConstant/2,3,by positivity [theoremBLowerConstant_pos],by norm_num,
        fun m n hm hn A => theoremB_infinityToInfinity (Nat.mul_pos hm hn) A⟩
    | some q =>
      by_cases he : q=1
      · subst q
        obtain ⟨C,hC,H⟩ := theoremB_infinityOne
        refine ⟨gaussianMomentFactor 1/2,C,by positivity [gaussianMomentFactor_one_pos],hC,?_⟩
        intro m n hm hn A
        letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
        letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
        obtain ⟨hL,hU⟩ := H m n A
        simp only [APSSTheoremBScale,APSSFiniteOperator,if_true]
        constructor
        · rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2 (by simpa only [mul_comm] using hL)
        · exact hU
      · have hq' : 1 < q := lt_of_le_of_ne hq (Ne.symm he)
        obtain ⟨C,hC,H⟩ := theoremB_infinityInput hq'
        refine ⟨gaussianMomentFactor 1/2,C,by positivity [gaussianMomentFactor_one_pos],hC,?_⟩
        intro m n hm hn A
        letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
        letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
        obtain ⟨hL,hU⟩ := H m n A
        simp only [APSSTheoremBScale,APSSFiniteOperator,if_neg he]
        exact ⟨by linarith,hU⟩
  | some p =>
    cases q with
    | none =>
      by_cases he : p=1
      · subst p
        exact ⟨_,1,theoremB_crossing_lower_constant_pos,by norm_num,
          fun m n hm hn A => by
            simpa [APSSTheoremBScale,APSSFiniteOperator] using theoremB_oneToInfinity_two_sided A⟩
      · have hp' : 1 < p := lt_of_le_of_ne hp (Ne.symm he)
        obtain ⟨c,C,hc,hC,H⟩ := theoremB_infinityOutput hp'
        exact ⟨c,C,hc,hC,fun m n hm hn A => by
          simpa [APSSTheoremBScale,APSSFiniteOperator,he] using H (Nat.mul_pos hm hn) A⟩
    | some q =>
      by_cases hq1 : q=1
      · subst q
        obtain ⟨c,C,hc,hC,H⟩ := sectionQOne_finite_two_sided hp
        exact ⟨c,C,hc,hC,fun m n hm hn A => by
          simpa [APSSTheoremBScale,APSSFiniteOperator] using H m n hm hn A⟩
      · have hq' : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
        by_cases hp1 : p=1
        · subst p
          by_cases hq2 : q<2
          · exact ⟨theoremBLowerConstant/2,3,by positivity [theoremBLowerConstant_pos],by norm_num,
              fun m n hm hn A => by
                simpa [APSSTheoremBScale,APSSFiniteOperator,hq1,hq2] using
                  theoremB_pone_subquadratic_exact (Nat.mul_pos hm hn) A hq'.le hq2⟩
          · exact ⟨_,max (gaussianMomentFactor q) (3/gaussianMaxLowerConstant),
              theoremB_crossing_lower_constant_pos,(gaussianMomentFactor_nonneg _).trans (le_max_left _ _),
              fun m n hm hn A => by
                simpa [APSSTheoremBScale,APSSFiniteOperator,hq1,hq2] using
                  theoremB_pone_crossing_exact (Nat.mul_pos hm hn) A (le_of_not_gt hq2)⟩
        · have hp' : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
          obtain ⟨c,C,hc,hC,H⟩ := conjectureB_all_interior hp' hq'
            (fun hp2 hq2 => hLS hp' hp2 hq2)
          exact ⟨c,C,hc,hC,fun m n hm hn A => by
            simpa [APSSTheoremBScale,APSSFiniteOperator,hq1,hp1] using H m n hm hn A⟩

#print axioms theoremB_all_exponents
end
end APSS
