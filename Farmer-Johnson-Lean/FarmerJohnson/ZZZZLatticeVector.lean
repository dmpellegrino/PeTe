import FarmerJohnson.ZZZLatticeExtension
import Mathlib.Analysis.Normed.Lp.PiLp

/-! The lattice lift is a contraction in every finite-dimensional ℓq norm,
including q=∞, by the coordinatewise estimate and Minkowski. -/
noncomputable section
open scoped BigOperators ENNReal

namespace FarmerJohnson.LatticeVector
open LatticeCycle LatticeCosets LatticeTransport LatticeCoordinates LatticeExtension

variable {κ : Type*} [Fintype κ] [Nonempty κ]
variable (q : ℝ≥0∞) [Fact (1≤q)]
abbrev Vec (q : ℝ≥0∞) (κ : Type*) := PiLp q (fun _ : κ => ℝ)

def vec (f : κ → ℝ) : Vec q κ := (WithLp.equiv q _).symm f

theorem norm_mono (x y : Vec q κ) (h : ∀ j, ‖x j‖≤‖y j‖) : ‖x‖≤‖y‖ := by
  by_cases hq : q=∞
  · subst q
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    apply ciSup_le
    intro j
    exact (h j).trans (le_ciSup (Set.finite_range fun j => ‖y j‖).bddAbove j)
  · have hq0 : q≠0 := by
      have h1 : 1≤q := Fact.out
      intro he
      rw [he] at h1
      norm_num at h1
    have hpos : 0<q.toReal := ENNReal.toReal_pos hq0 hq
    rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]
    apply Real.rpow_le_rpow
    · positivity
    · apply Finset.sum_le_sum
      intro j hj
      exact Real.rpow_le_rpow (norm_nonneg _) (h j) hpos.le
    · positivity

theorem norm_absVector (x : Vec q κ) : ‖vec q (fun j => |x j|)‖ = ‖x‖ := by
  apply le_antisymm
  · apply norm_mono
    intro j
    change ‖|x j|‖≤‖x j‖
    simp
  · apply norm_mono
    intro j
    change ‖x j‖≤‖|x j|‖
    simp

variable {ι : Type*} [Fintype ι]
variable (L : ℕ) [NeZero (2*L)]

def lift (v : ι → κ → ℤ) (z : BlockCube L ι) : Vec q κ :=
  vec q (fun j => coordExtend L v j z)

def columnVec (v : ι → κ → ℤ) (k : ι) : Vec q κ :=
  vec q (fun j => (v k j:ℝ))

def weights (v : ι → κ → ℤ) (k : ι) : ℝ := ‖columnVec q v k‖

omit [Nonempty κ] [Fintype ι] in
theorem sum_apply (s : Finset ι) (f : ι → Vec q κ) (j : κ) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, PiLp.add_apply, ih]

theorem lift_contraction (v : ι → κ → ℤ) (z z' : BlockCube L ι) :
    ‖lift q L v z-lift q L v z'‖ ≤ weightedDist L (weights q v) z z' := by
  let D : ι → ℝ := fun k => CubeInvariant.hammingDist (z k) (z' k)
  have hD (k : ι) : 0≤D k := by
    unfold D CubeInvariant.hammingDist
    apply Finset.sum_nonneg
    intro j hj
    split_ifs <;> norm_num
  let A : ι → Vec q κ := fun k => D k • vec q (fun j => |(columnVec q v k) j|)
  calc
    _ ≤ ‖∑ k, A k‖ := by
      apply norm_mono
      intro j
      rw [sum_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      have he : (∑ k, A k j) = weightedDist L (coordWeights v j) z z' := by
        unfold weightedDist
        apply Finset.sum_congr rfl
        intro k hk
        change D k * |(v k j:ℝ)| = ((v k j).natAbs:ℝ) * D k
        rw [Int.cast_natAbs, mul_comm, Int.cast_abs]
      rw [he, abs_of_nonneg (weightedDist_nonneg L _ (fun k => by unfold coordWeights; positivity) z z')]
      exact coordExtend_bound L v j z z'
    _ ≤ ∑ k, ‖A k‖ := norm_sum_le _ _
    _ = _ := by
      unfold weightedDist weights
      apply Finset.sum_congr rfl
      intro k hk
      change ‖D k • vec q (fun j => |(columnVec q v k) j|)‖ = ‖columnVec q v k‖ * D k
      rw [norm_smul, norm_absVector, Real.norm_eq_abs, abs_of_nonneg (hD k), mul_comm]

omit [Fintype κ] [Nonempty κ] [Fact (1≤q)] in
theorem lift_on_fiber (v : ι → κ → ℤ) (x : κ → ℕ) (hx : ∀ j, x j≤L)
    (u : Fiber (fun k j => (v k j : ZMod (2*L))) (fun j => (x j : ZMod (2*L)))) :
    lift q L v (torusEmbed L u.val) = vec q (fun j => (x j:ℝ)) := by
  ext j
  exact coordExtend_fiber L v x hx u j

end FarmerJohnson.LatticeVector

#print axioms FarmerJohnson.LatticeVector.norm_mono
#print axioms FarmerJohnson.LatticeVector.norm_absVector
#print axioms FarmerJohnson.LatticeVector.lift_contraction
#print axioms FarmerJohnson.LatticeVector.lift_on_fiber
