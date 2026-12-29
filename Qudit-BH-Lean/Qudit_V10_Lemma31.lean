/- Lemma 3.1: operator norm reduction and expected HS lower bound. -/
import Qudit_V10_Lemma31_Norm
import Qudit_V10_Lemma31_Lower
import Qudit_V10_Lemma31_Slice
open scoped BigOperators InnerProductSpace
open Finset
namespace QuditLemma31
noncomputable section
open Classical QuditAmplification QuditLemma61 QuditMatrixLeft HS
local notation "H(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (H(I) →L[ℂ] H(I))
variable {ν κ J : Type*} [Fintype ν] [Fintype κ] [Nonempty κ] [Fintype J] [Nonempty J]

/-- All one-active-site operators are represented by the coefficients Z;
    their partial trace at each active site is zero. -/
theorem lemma31 (Z : ν→κ→κ→Op(J)) (hZ : ∀ v, ∑ p,Z v p p = 0) :
    (∀ eps del : (ν×κ)→Bool,
      ‖Lower.reduced Z eps del‖ ≤ 4*Real.sqrt (Fintype.card κ : ℝ)*‖∑ v,block v (Z v)‖) ∧
    ‖matrixHS (∑ v,block v (Z v))‖ / 3 ≤
      (𝔼 eps : (ν×κ)→Bool, 𝔼 del : (ν×κ)→Bool, ‖matrixHS (Lower.reduced Z eps del)‖) := by
  constructor
  · intro eps del
    exact Slice.operator_bound Z hZ eps del
      (fun X htr => Norm.general_sums X (fun v=>site v (X v)) htr (fun v=>site_coord v _))
  · exact Lower.expected_lower Z hZ

end
end QuditLemma31
#print axioms QuditLemma31.lemma31
