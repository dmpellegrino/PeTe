import FarmerJohnson.CKSupTestingRecovery
import FarmerJohnson.CKRetraction

/-! Infinite compact Hausdorff C(K) admits every finite sup-norm
retract. Hence the actual whole-space testing identity, including the
value ∞, transfers with precisely the same graph availability premise. -/
open scoped ENNReal
namespace FarmerJohnson.CK
noncomputable section

variable {K X Y : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
  [NormedAddCommGroup X] [PseudoMetricSpace Y]

def ckTestSup (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (T : X → Y) (p : ℝ) : ENNReal :=
  ⨆ F : {F : C(K,ℝ) → X // LipschitzWith 1 F}, Summing.piLExtended (T ∘ F.val) p

def pointedCKTestSup (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (T : X → Y) (p : ℝ) : ENNReal :=
  ⨆ F : {F : C(K,ℝ) → X // LipschitzWith 1 F ∧ F 0 = 0}, Summing.piLExtended (T ∘ F.val) p

omit [T2Space K] [Infinite K] in
theorem ckTestSup_le (T : X → Y) (p : ℝ) (hp : 0 < p) :
    ckTestSup K T p ≤ Summing.piLExtended T p := by
  apply iSup_le
  intro F
  exact Summing.piLExtended_precompose T F.val F.property p hp

omit [T2Space K] [Infinite K] in
theorem pointedCKTestSup_le (T : X → Y) (p : ℝ) :
    pointedCKTestSup K T p ≤ ckTestSup K T p := by
  apply iSup_le
  intro F
  exact le_iSup (fun H : {H : C(K,ℝ) → X // LipschitzWith 1 H} =>
    Summing.piLExtended (T ∘ H.val) p) ⟨F.val,F.property.1⟩

theorem pointed_supNormTest_le_pointedCK (T : X → Y) (p : ℝ) (hp : 0 < p) :
    pointedSupNormTestSup T p ≤ pointedCKTestSup K T p := by
  apply iSup_le
  intro n
  apply iSup_le
  intro F
  obtain ⟨P,J,hP,hJ,hPJ⟩ := infinite_ck_finite_retract (K := K) n.val
  let H : C(K,ℝ) → X := F.val ∘ P
  have hH : LipschitzWith 1 H := by simpa only [one_mul] using F.property.1.comp hP
  have hH0 : H 0 = 0 := by simp [H,F.property.2]
  have he : (T ∘ H) ∘ J = T ∘ F.val := by
    funext z
    exact congrArg (T ∘ F.val) (hPJ z)
  have Hbound := Summing.piLExtended_precompose (T ∘ H) J hJ.lipschitz p hp
  rw [he] at Hbound
  exact Hbound.trans (le_iSup (fun H : {H : C(K,ℝ) → X // LipschitzWith 1 H ∧ H 0=0} =>
    Summing.piLExtended (T ∘ H.val) p) ⟨H,hH,hH0⟩)

/-- Full C(K) testing identity, in the stronger pointed version. -/
theorem pointed_ck_testing_of_graphs (T : X → Y) (p : ℝ) (hp : 1 ≤ p)
    (hpackages : FiberSupTestAvailable X) :
    Summing.piLExtended T p = pointedCKTestSup K T p := by
  apply le_antisymm
  · rw [pointed_sup_norm_testing_of_graphs T p hp hpackages]
    exact pointed_supNormTest_le_pointedCK T p (by linarith)
  · exact (pointedCKTestSup_le T p).trans (ckTestSup_le T p (by linarith))

/-- First assertion of the article's C(K) theorem, with the sole
remaining graph-construction hypothesis. -/
theorem ck_testing_of_graphs (T : X → Y) (p : ℝ) (hp : 1 ≤ p)
    (hpackages : FiberSupTestAvailable X) :
    Summing.piLExtended T p = ckTestSup K T p := by
  apply le_antisymm
  · rw [pointed_ck_testing_of_graphs (K := K) T p hp hpackages]
    exact pointedCKTestSup_le T p
  · exact ckTestSup_le T p (by linarith)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.ckTestSup_le
#print axioms FarmerJohnson.CK.pointedCKTestSup_le
#print axioms FarmerJohnson.CK.pointed_supNormTest_le_pointedCK
#print axioms FarmerJohnson.CK.pointed_ck_testing_of_graphs
#print axioms FarmerJohnson.CK.ck_testing_of_graphs
