import FarmerJohnson.IntegralGlobalAssembly
import FarmerJohnson.IntegralBlockUnion
open scoped BigOperators ENNReal Topology
open Filter
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]

def cZeroBlocks : Set (lp E ∞) :=
  {x | Tendsto (fun j => ‖x j‖) atTop (𝓝 0)}

theorem single_vanishes (j : ℕ) (a : E j) : lp.single ∞ j a ∈ cZeroBlocks := by
  change Tendsto (fun k => ‖lp.single ∞ j a k‖) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  apply eventually_atTop.2
  refine ⟨j+1,fun k hk => ?_⟩
  have hne : k ≠ j := by omega
  simp [Pi.single_apply, hne]

def cZeroInsert (j : ℕ) (a : E j) : cZeroBlocks (E := E) :=
  ⟨lp.single ∞ j a, single_vanishes j a⟩

theorem cZeroInsert_isometry (j : ℕ) : Isometry (cZeroInsert (E:=E) j) := by
  haveI : Fact (1 ≤ (∞ : ENNReal)) := ⟨le_top⟩
  intro a b
  exact lp.isometry_single (E:=E) (p:=∞) j a b

theorem lpTop_dist_single_cross (i j : ℕ) (hij : i ≠ j) (a : E i) (b : E j) :
    dist (lp.single ∞ i a) (lp.single ∞ j b) = max ‖a‖ ‖b‖ := by
  rw [dist_eq_norm]
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (by positivity)
    intro k
    change ‖lp.single ∞ i a k - lp.single ∞ j b k‖ ≤ _
    by_cases hki : k=i
    · subst k
      simp [lp.single_apply_ne, hij, le_max_left]
    · by_cases hkj : k=j
      · subst k
        simp [lp.single_apply_ne, hki, le_max_right]
      · simp [lp.single_apply_ne, hki, hkj]
  · apply max_le
    · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (lp.single ∞ i a-lp.single ∞ j b) i
      change ‖lp.single ∞ i a i - lp.single ∞ j b i‖ ≤ _ at h
      simpa [lp.single_apply_ne,hij] using h
    · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (lp.single ∞ i a-lp.single ∞ j b) j
      change ‖lp.single ∞ i a j - lp.single ∞ j b j‖ ≤ _ at h
      simpa [lp.single_apply_ne,Ne.symm hij] using h

theorem cZero_dist_single_cross (i j : ℕ) (hij : i ≠ j) (a : E i) (b : E j) :
    dist (cZeroInsert i a) (cZeroInsert j b) = max ‖a‖ ‖b‖ :=
  lpTop_dist_single_cross i j hij a b

theorem lpTwo_dist_single_le (i j : ℕ) (a : E i) (b : E j) :
    dist (lp.single 2 i a) (lp.single 2 j b) ≤ ‖a‖ + ‖b‖ := by
  have h := dist_triangle (lp.single 2 i a) 0 (lp.single 2 j b)
  simpa [lp.norm_single (by norm_num : 0 < (2:ENNReal))] using h

theorem lpTwo_proj_contraction (j : ℕ) : LipschitzWith 1 (fun x : lp E 2 => x j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one,one_mul,dist_eq_norm,lp.coeFn_sub,Pi.sub_apply] using
    lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (x-y) j

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.single_vanishes
#print axioms FarmerJohnson.IntegralBlock.cZeroInsert_isometry
#print axioms FarmerJohnson.IntegralBlock.lpTop_dist_single_cross
#print axioms FarmerJohnson.IntegralBlock.cZero_dist_single_cross
#print axioms FarmerJohnson.IntegralBlock.lpTwo_dist_single_le
#print axioms FarmerJohnson.IntegralBlock.lpTwo_proj_contraction
