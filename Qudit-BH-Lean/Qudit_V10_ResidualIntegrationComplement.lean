/- Actual deletion of the evaluated tensor sites; no isometry is assumed. -/
import Qudit_V10_ResidualIntegrationIterate

open scoped BigOperators InnerProductSpace
open Finset
namespace QuditResidualIntegration
open Classical QuditAmplification QuditLemma61 QuditMatrixLeft
open QuditGlobalMatrixNorm QuditBlockConcrete
noncomputable section
attribute [local instance 10000] decEqUniform
variable {V κ J : Type*} [Fintype V] [Fintype κ] [Nonempty κ] [Fintype J]

def clearedSites (E : ℕ→Finset V) (j : ℕ) : Finset V := (Finset.range j).biUnion E

theorem mem_clearedSites (E : ℕ→Finset V) (j : ℕ) (w : V) :
    w ∈ clearedSites E j ↔ ∃ k < j, w ∈ E k := by
  simp [clearedSites]

theorem factorsAfter_replace (E : ℕ → Finset V) (X : J→V→ROp κ) (j : ℕ) :
    factorsAfter E X j = replaceBlock (clearedSites E j) X := by
  funext i w
  by_cases h : w ∈ clearedSites E j
  · rw [factorsAfter_identity E X i w j ((mem_clearedSites E j w).mp h)]
    simp [replaceBlock,h]
  · rw [factorsAfter_unchanged E X i w j (fun k hk hw => h ((mem_clearedSites E j w).mpr ⟨k,hk,hw⟩))]
    simp [replaceBlock,h]

/-- The surviving polynomial is on the exact complement of the evaluated sites. -/
def complementPoly (E : ℕ→Finset V) (X : J→V→ROp κ) (a : J→ℂ) (j : ℕ) :
    ROp ({v : V // v ∉ clearedSites E j}→κ) :=
  polynomial (fun i v => X i v.val) a

theorem factorsAfter_complement_norms (E : ℕ→Finset V) (X : J→V→ROp κ)
    (a : J→ℂ) (j : ℕ) :
    ‖polynomial (factorsAfter E X j) a‖ = ‖complementPoly E X a j‖ ∧
    ‖matrixHS (polynomial (factorsAfter E X j) a)‖ =
      ‖matrixHS (complementPoly E X a j)‖ := by
  rw [factorsAfter_replace]
  let U := liftEquiv (QuditBlockConcrete.split (I:=κ) (clearedSites E j))
  have h := replaced_split (clearedSites E j) X a
  constructor
  · rw [← unitaryConj_norm U, h,flatAmp_norm_eq]
    rfl
  · rw [← conj_hs (QuditBlockConcrete.split (I:=κ) (clearedSites E j))
      (polynomial (replaceBlock (clearedSites E j) X) a),h,amp_hs]
    rfl

/-- The weighted theorem needs only to be applied on the surviving sites.
    This form makes its exact required premise explicit. -/
theorem weighted_iterated_complement {G : Type*} [Fintype G]
    (E : ℕ→Finset V) (X : J→V→ROp κ) (v : ∀ k,J→↥(E k))
    (a : J→ℂ) (j : ℕ)
    (hd : ∀ k < j, ∀ l < k, Disjoint (E l) (E k))
    (h : ∀ k < j, ∀ i (w : ↥(E k)), w ≠ v k i → X i w = 1)
    (htr : ∀ k < j, ∀ i, QuditLocalHS.normalizedTrace (X i (v k i)) = 0)
    (g : J→G) (w : G→ℝ) (hw : ∀ t, 0≤w t) (C : ℝ) (hC : 0 ≤ C)
    (hweighted : ∀ p : Prefix E κ j,
      (∑ t, w t * ‖matrixHS (complementPoly E X
        (maskCoeff g t (coeffAfter E X v a j p)) j)‖) ≤
      C * ‖complementPoly E X (coeffAfter E X v a j p) j‖) :
    (∑ t, w t * ‖matrixHS (polynomial X (maskCoeff g t a))‖) ≤
      (3:ℝ)^j * C * (4 * Real.sqrt (Fintype.card κ : ℝ))^j * ‖polynomial X a‖ := by
  apply weighted_iterated E X v a j hd h htr g w hw C hC
  intro p
  unfold opAfter
  simp_rw [(factorsAfter_complement_norms E X _ j).2,
    (factorsAfter_complement_norms E X _ j).1]
  exact hweighted p

end
end QuditResidualIntegration
#print axioms QuditResidualIntegration.factorsAfter_complement_norms
#print axioms QuditResidualIntegration.weighted_iterated_complement
