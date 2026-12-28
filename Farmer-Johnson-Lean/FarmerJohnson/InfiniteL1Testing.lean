import FarmerJohnson.GlobalL1Testing
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Global metric testing in the actual space of absolutely summable real
sequences (Mathlib's lp ℝ 1 on ℕ). Finite-coordinate ℓ₁ spaces are embedded
by zero extension, with exact preservation of distance. -/
open scoped BigOperators ENNReal
namespace FarmerJohnson.Summing
noncomputable section

universe u v
variable {ι : Type u} [Fintype ι]

abbrev RealL1 := lp (fun _ : ℕ => ℝ) 1

def finiteL1Coord (x : PiLp 1 (fun _ : ι => ℝ)) (n : ℕ) : ℝ :=
  if h : n < Fintype.card ι then x ((Fintype.equivFin ι).symm ⟨n,h⟩) else 0

/-- The finite vector is placed in the first card(ι) coordinates of ℓ₁. -/
def finiteL1IntoLp (x : PiLp 1 (fun _ : ι => ℝ)) : RealL1 :=
  ∑ n ∈ Finset.range (Fintype.card ι), lp.single 1 n (finiteL1Coord x n)

theorem finiteL1IntoLp_dist (x y : PiLp 1 (fun _ : ι => ℝ)) :
    dist (finiteL1IntoLp x) (finiteL1IntoLp y) = dist x y := by
  rw [dist_eq_norm, finiteL1IntoLp, finiteL1IntoLp, ← Finset.sum_sub_distrib]
  simp_rw [← lp.single_sub]
  have h := lp.norm_sum_single (p := 1) (by norm_num : 0 < (1:ENNReal).toReal)
    (fun n => finiteL1Coord x n - finiteL1Coord y n) (Finset.range (Fintype.card ι))
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  rw [h, PiLp.dist_eq_of_L1, Finset.sum_range]
  apply Fintype.sum_equiv (Fintype.equivFin ι).symm
  intro i
  simp [finiteL1Coord, i.isLt, Real.dist_eq, Real.norm_eq_abs]

theorem finiteL1IntoLp_isometry : Isometry (finiteL1IntoLp (ι := ι)) :=
  isometry_iff_dist_eq.mpr finiteL1IntoLp_dist

variable {X : Type u} {Y : Type v} [MetricSpace X] [PseudoMetricSpace Y]

/-- Any bound on all finite subsets of actual ℓ₁ tests bounds every
finite-dimensional ℓ₁ test, through the isometric zero extension. -/
theorem admissible_of_l1_subsets (T : X → Y) (p C : ℝ)
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (h : ∀ (s : Set RealL1), s.Finite → ∀ (F : s → X),
      LipschitzWith 1 F → Admissible (T ∘ F) p C) : Admissible T p C := by
  apply global_admissible_of_finite_l1 T p C hp hC
  intro J inst s hs F hF
  let t : Set RealL1 := finiteL1IntoLp (ι := J) '' s
  have ht : t.Finite := hs.image _
  let e : s → t := fun x => ⟨finiteL1IntoLp x.val,x.val,x.property,rfl⟩
  let G : t → s := fun y => ⟨Classical.choose y.property,(Classical.choose_spec y.property).1⟩
  have hG (y : t) : finiteL1IntoLp (G y).val = y.val := (Classical.choose_spec y.property).2
  have hGe (x : s) : G (e x) = x := by
    apply Subtype.ext
    exact finiteL1IntoLp_isometry.injective (hG (e x))
  have heL : LipschitzWith 1 e := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,Subtype.dist_eq,e,finiteL1IntoLp_dist,le_refl]
  have hGL : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,Subtype.dist_eq,← finiteL1IntoLp_dist,hG,hG]
    exact le_rfl
  have hFG : LipschitzWith 1 (F ∘ G) := by simpa using hF.comp hGL
  have H := admissible_precompose (T ∘ (F ∘ G)) e heL p C (by linarith) hC (h t ht (F ∘ G) hFG)
  convert H using 1
  funext x
  exact congrArg (T ∘ F) (hGe x).symm

/-- The precise index of finite ℓ₁ tests in the manuscript. -/
def L1Tests (X : Type u) [MetricSpace X] :=
  Σ s : Set RealL1, {F : s → X // s.Finite ∧ LipschitzWith 1 F}

def l1TestValue (T : X → Y) (p : ℝ) (t : L1Tests X) : ENNReal :=
  piLExtended (T ∘ t.2.val) p

/-- Exact testing for arbitrary metric maps on finite subsets of actual
ℓ₁, in ENNReal, including the nonsumming/infinite case. -/
theorem piLExtended_eq_l1_tests (T : X → Y) (p : ℝ) (hp : 1 ≤ p) :
    piLExtended T p = ⨆ t : L1Tests X, l1TestValue T p t := by
  let K := ⨆ t : L1Tests X, l1TestValue T p t
  change piLExtended T p = K
  have hp0 : 0 < p := by linarith
  apply le_antisymm
  · by_cases hK : K = ⊤
    · rw [hK]; exact le_top
    · have hc : ENNReal.ofReal K.toReal = K := ENNReal.ofReal_toReal hK
      rw [← hc]
      apply piLExtended_le_of_admissible _ _ _ ENNReal.toReal_nonneg
      apply admissible_of_l1_subsets T p K.toReal hp ENNReal.toReal_nonneg
      intro s hs F hF
      apply (piLExtended_le_iff_admissible _ p K.toReal hp0 ENNReal.toReal_nonneg).mp
      rw [hc]
      exact le_iSup (l1TestValue T p) ⟨s,F,hs,hF⟩
  · apply iSup_le
    intro t
    exact piLExtended_precompose T t.2.val t.2.property.2 p hp0

end
end FarmerJohnson.Summing
#print axioms FarmerJohnson.Summing.finiteL1IntoLp_dist
#print axioms FarmerJohnson.Summing.finiteL1IntoLp_isometry
#print axioms FarmerJohnson.Summing.admissible_of_l1_subsets
#print axioms FarmerJohnson.Summing.piLExtended_eq_l1_tests
