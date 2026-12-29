/- Actual exact-support BH constants, uniform in the number of sites
   and in arbitrary site-dependent orthonormal local bases. -/
import Qudit_V10_MainIntegrationBasis

open scoped BigOperators Topology InnerProductSpace InnerProduct
open Filter
namespace QuditMainIntegration
open Classical QuditExponentSelection QuditExponentDeduction
  QuditMatrixLeft QuditAmplification QuditLemma31.HS
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
attribute [local instance 10000] decEqUniform
variable {ν κ A : Type*} [Fintype ν] [Fintype κ] [Fintype A] {d : ℕ}

def coefficientNorm (X : ν → Option A → Op κ) (T : Op (ν → κ)) (d : ℕ) : ℝ :=
  (∑ w : DegreeWords ν A d, ‖coeff X T w.val‖ ^ (2*(d:ℝ)/((d:ℝ)+1))) ^
    (((d:ℝ)+1)/(2*(d:ℝ)))

def groupedNorm (b : Supports ν d → (Fin d → A) → ℂ) : ℝ :=
  (∑ S, ∑ t, ‖b S t‖ ^ (2*(d:ℝ)/((d:ℝ)+1))) ^ (((d:ℝ)+1)/(2*(d:ℝ)))

theorem coefficientNorm_grouped (X : ν → Option A → Op κ) (T : Op (ν → κ)) (d : ℕ) :
    coefficientNorm X T d = groupedNorm (d:=d) (fun S t => coeff X T (groupWord S t)) := by
  unfold coefficientNorm groupedNorm
  congr 1
  rw [← Fintype.sum_prod_type (fun p : Supports ν d × (Fin d → A) => ‖coeff X T (groupWord p.1 p.2)‖ ^ (2*(d:ℝ)/((d:ℝ)+1)))]
  exact (Fintype.sum_equiv (groupedEquiv (ν:=ν) (A:=A) (d:=d))
    (fun p : Supports ν d × (Fin d → A) =>
      ‖coeff X T (groupWord p.1 p.2)‖ ^ (2*(d:ℝ)/((d:ℝ)+1)))
    (fun w : DegreeWords ν A d => ‖coeff X T w.val‖ ^ (2*(d:ℝ)/((d:ℝ)+1)))
    (fun _ => rfl)).symm

theorem coefficientNorm_groupOperator [Nonempty κ] (X : ν → Option A → Op κ) (hX : BasisValid X)
    (b : Supports ν d → (Fin d → A) → ℂ) :
    coefficientNorm X (groupOperator X b) d = groupedNorm b := by
  rw [coefficientNorm_grouped]
  congr 1
  funext S t
  exact groupOperator_coeff X hX b S t

theorem coefficientNorm_nonneg (X : ν → Option A → Op κ) (T : Op (ν → κ)) (d : ℕ) :
    0 ≤ coefficientNorm X T d := Real.rpow_nonneg
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _

theorem coefficientNorm_zero (X : ν → Option A → Op κ) (d : ℕ) (hd : 0 < d) :
    coefficientNorm X 0 d = 0 := by
  have hz : matrixHS (0 : Op (ν → κ)) = 0 := by
    ext ⟨i,j⟩
    simp [matrixHS_apply]
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : (2*(d:ℝ)/((d:ℝ)+1)) ≠ 0 := by positivity
  have hq : (((d:ℝ)+1)/(2*(d:ℝ))) ≠ 0 := by positivity
  simp [coefficientNorm,coeff,hsInner,hz,Real.zero_rpow hp,Real.zero_rpow hq]

/-- Explicit identification of the actual matrix inequality with the
   grouped numerical theorem, with just the weighted residual hypothesis. -/
theorem concrete_fixed_degree [Nonempty ν] [Nonempty κ]
    (K : ℕ) (hK : 2 ≤ K) (hA : Fintype.card A = K^2-1) (hd : 0 < d) (C : ℝ) (hC : 0 ≤ C)
    (X : ν → Option A → Op κ) (hX : BasisValid X)
    (b : Supports ν d → (Fin d → A) → ℂ)
    (hW : ∀ j : Fin d, ((d-j.val : ℕ) : ℝ) *
      QuditWeights.W (fun R : Supports ν (d-j) => R.val)
        (residual (fun S => ‖matrixHS (groupPart X b S)‖) j) ≤
        C^d * ‖groupOperator X b‖ * (K:ℝ) ^ ((j.val:ℝ)/2)) :
    groupedNorm b ≤ C^d * (K:ℝ)^(((d:ℝ)+3)/4) * ‖groupOperator X b‖ := by
  have hcard : Fintype.card (Fin d → A) = (K^2-1)^d := by simp [hA]
  have hh := QuditExponentGrouped.grouped_bound hd K hK
    (C^d * ‖groupOperator X b‖) (by positivity) hcard
    (fun S t => ‖b S t‖) (fun S t => norm_nonneg _) (by
      intro j
      have he : (fun S : Supports ν d => Real.sqrt (∑ t, ‖b S t‖^2)) =
          (fun S => ‖matrixHS (groupPart X b S)‖) :=
        funext (fun S => (groupPart_parseval X hX b S).symm)
      rw [he]
      have hi : (@Subtype.fintype (Finset ν) (fun R => R.card = d-j.val)
          (fun R => decEqUniform ℕ R.card (d-j.val)) Finset.fintype) =
          (@Subtype.fintype (Finset ν) (fun R => R.card = d-j.val)
          (fun R => instDecidableEqNat R.card (d-j.val)) Finset.fintype) :=
        Subsingleton.elim _ _
      have hh := hW j
      rw [hi] at hh
      exact hh)
  unfold groupedNorm
  have hi : (@Subtype.fintype (Finset ν) (fun R => R.card = d)
      (fun R => decEqUniform ℕ R.card d) Finset.fintype) =
      (@Subtype.fintype (Finset ν) (fun R => R.card = d)
      (fun R => instDecidableEqNat R.card d) Finset.fintype) :=
    Subsingleton.elim _ _
  rw [hi]
  calc
    _ ≤ (C^d * ‖groupOperator X b‖) * (K:ℝ)^(((d:ℝ)+3)/4) := hh
    _ = _ := mul_right_comm _ _ _

abbrev Alphabet (K : ℕ) := Fin (K^2-1)
abbrev LocalBasis (K n : ℕ) := Fin n → Option (Alphabet K) → Op (Fin K)

/-- Weighted residual hypothesis in the concrete operator model. It is
    deliberately isolated to serve as the interface to the Section 3
    iteration proof; it is not a new axiom. -/
def ResidualEstimate (K : ℕ) (C : ℝ) : Prop :=
  ∀ (n d : ℕ), 0 < d → d ≤ n →
    ∀ (X : LocalBasis K n), BasisValid X →
    ∀ (b : Supports (Fin n) d → (Fin d → Alphabet K) → ℂ) (j : Fin d),
      ((d-j.val : ℕ) : ℝ) *
      QuditWeights.W (fun R : Supports (Fin n) (d-j) => R.val)
        (residual (fun S => ‖matrixHS (groupPart X b S)‖) j) ≤
          C^d * ‖groupOperator X b‖ * (K:ℝ) ^ ((j.val:ℝ)/2)

theorem uniform_fixed_degree (K : ℕ) (hK : 2 ≤ K) (C : ℝ) (hC : 0 ≤ C)
    (hres : ResidualEstimate K C) (n d : ℕ) (hd : 0 < d) (hn : d ≤ n)
    (X : LocalBasis K n) (hX : BasisValid X) (T : Op (Fin n → Fin K))
    (hT : ExactDegree X T d) :
    coefficientNorm X T d ≤ C^d * (K:ℝ)^(((d:ℝ)+3)/4) * ‖T‖ := by
  letI : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hK)
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (hd.trans_le hn)
  have hc : Fintype.card (Option (Alphabet K)) = Fintype.card (Fin K)*Fintype.card (Fin K) := by
    simp only [Fintype.card_option,Fintype.card_fin]
    have hp : 1 ≤ K^2 := by nlinarith
    simpa only [pow_two] using Nat.sub_add_cancel hp
  let b : Supports (Fin n) d → (Fin d → Alphabet K) → ℂ := fun S t => coeff X T (groupWord S t)
  have hOp : groupOperator X b = T := exactDegree_groupOperator X hX hc T hT
  have H := concrete_fixed_degree K hK (Fintype.card_fin _) hd C hC X hX b
    (hres n d hd hn X hX b)
  rw [hOp] at H
  rw [coefficientNorm_grouped]
  exact H

/-- All ratios at fixed K,d over every possible n and local basis; include
    0 to cover the empty parameter range without making a basis-existence
    assumption. For d>0 the supremum is the least nonnegative constant
    in the intrinsic exact-support inequality. -/
def BHValues (K d : ℕ) : Set ℝ :=
  {x | x = 0 ∨ ∃ n : ℕ, d ≤ n ∧ ∃ (X : LocalBasis K n) (T : Op (Fin n → Fin K)),
    BasisValid X ∧ ExactDegree X T d ∧ 0 < ‖T‖ ∧
      x = coefficientNorm X T d / ‖T‖}

def BHConstant (K d : ℕ) : ℝ := if d=0 then 1 else sSup (BHValues K d)

def beta (K : ℕ) : ℝ := limsup (fun d : ℕ => BHConstant K d ^ (1/(d:ℝ))) atTop

theorem values_nonempty (K d : ℕ) : (BHValues K d).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem values_bounded (K : ℕ) (hK : 2 ≤ K) (C : ℝ) (hC : 0 ≤ C)
    (hres : ResidualEstimate K C) (d : ℕ) (hd : 0 < d) :
    ∀ x ∈ BHValues K d, x ≤ C^d * (K:ℝ)^(((d:ℝ)+3)/4) := by
  intro x hx
  rcases hx with h | ⟨n,hn,X,T,hX,hT,hnorm,rfl⟩
  · rw [h]
    positivity
  · apply (div_le_iff₀ hnorm).2
    exact uniform_fixed_degree K hK C hC hres n d hd hn X hX T hT

theorem constant_nonneg (K : ℕ) (hK : 2 ≤ K) (C : ℝ) (hC : 0 ≤ C)
    (hres : ResidualEstimate K C) (d : ℕ) : 0 ≤ BHConstant K d := by
  by_cases h : d=0
  · simp [BHConstant,h]
  · rw [BHConstant,if_neg h]
    exact le_csSup ⟨_,values_bounded K hK C hC hres d (Nat.pos_of_ne_zero h)⟩ (Or.inl rfl)

theorem constant_upper (K : ℕ) (hK : 2 ≤ K) (C : ℝ) (hC : 0 ≤ C)
    (hres : ResidualEstimate K C) (d : ℕ) (hd : 0 < d) :
    BHConstant K d ≤ C^d * (K:ℝ)^(((d:ℝ)+3)/4) := by
  rw [BHConstant,if_neg hd.ne']
  exact csSup_le (values_nonempty K d) (values_bounded K hK C hC hres d hd)

/-- The supremum is itself a valid constant for all finite dimensions. -/
theorem constant_valid (K : ℕ) (hK : 2 ≤ K) (C : ℝ) (hC : 0 ≤ C)
    (hres : ResidualEstimate K C) (n d : ℕ) (hd : 0 < d) (hn : d ≤ n)
    (X : LocalBasis K n) (hX : BasisValid X) (T : Op (Fin n → Fin K))
    (hT : ExactDegree X T d) : coefficientNorm X T d ≤ BHConstant K d * ‖T‖ := by
  by_cases hz : T = 0
  · subst T
    rw [coefficientNorm_zero X d hd,norm_zero,mul_zero]
  · have hp : 0 < ‖T‖ := norm_pos_iff.mpr hz
    apply (div_le_iff₀ hp).1
    rw [BHConstant,if_neg hd.ne']
    exact le_csSup ⟨_,values_bounded K hK C hC hres d hd⟩
      (Or.inr ⟨n,hn,X,T,hX,hT,hp,rfl⟩)

/-- Conversely, every nonnegative constant valid for every dimension and
    basis dominates this supremum. -/
theorem constant_least (K d : ℕ) (hd : 0 < d) (D : ℝ) (hD : 0 ≤ D)
    (hvalid : ∀ n : ℕ, d ≤ n → ∀ (X : LocalBasis K n), BasisValid X →
      ∀ (T : Op (Fin n → Fin K)), ExactDegree X T d →
        coefficientNorm X T d ≤ D * ‖T‖) :
    BHConstant K d ≤ D := by
  rw [BHConstant,if_neg hd.ne']
  apply csSup_le (values_nonempty K d)
  intro x hx
  rcases hx with h | ⟨n,hn,X,T,hX,hT,hnorm,rfl⟩
  · simpa [h] using hD
  · exact (div_le_iff₀ hnorm).2 (hvalid n hn X hX T hT)

/-- Final conjectural upper exponent, reduced to precisely the residual
    estimate for concrete operators (uniformly in all dimensions). -/
theorem beta_upper (K : ℕ) (hK : 2 ≤ K) (C : ℝ) (hC : 0 ≤ C)
    (hres : ResidualEstimate K C) :
    beta K ≤ C * (K:ℝ)^(1/4:ℝ) := by
  exact QuditExponentLimsup.beta_bound C (K:ℝ) hC (by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hK))
    (BHConstant K) (constant_nonneg K hK C hC hres) (constant_upper K hK C hC hres)

end
end QuditMainIntegration
#print axioms QuditMainIntegration.coefficientNorm_grouped
#print axioms QuditMainIntegration.concrete_fixed_degree
#print axioms QuditMainIntegration.uniform_fixed_degree
#print axioms QuditMainIntegration.constant_upper
#print axioms QuditMainIntegration.constant_valid
#print axioms QuditMainIntegration.constant_least
#print axioms QuditMainIntegration.beta_upper
