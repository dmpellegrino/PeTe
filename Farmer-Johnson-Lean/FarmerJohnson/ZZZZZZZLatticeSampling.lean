import FarmerJohnson.ZZZZZLatticeLift
import FarmerJohnson.ZZZZZZWeightedBlock
import FarmerJohnson.UniformPushforward
import FarmerJohnson.SamplingLiminf

/-! The lattice lift supplies actual finite probability couplings for
the lower-limit sampling theorem, in the correct weighted metric. -/
noncomputable section
open scoped BigOperators ENNReal
open Filter Topology

namespace FarmerJohnson.LatticeSampling
open LatticeCycle LatticeCosets LatticeTransport LatticeVector LatticeLift
open UniformPushforward

variable {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ] [Nonempty κ]
variable (x : α → κ → ℕ) (L : ℕ) [NeZero (2*L)]
variable (q : ℝ≥0∞) [Fact (1≤q)]

abbrev W := WeightedBlock.Cube L (weights q (columns x))

instance : Fact (∀ i : Labels x, 0<weights q (columns x) i) := ⟨basis_weight_pos x q⟩

structure Label (x : α → κ → ℕ) (q : ℝ≥0∞) where
  val : α

instance : PseudoMetricSpace (Label x q) :=
  PseudoMetricSpace.induced (point x q ∘ Label.val) inferInstance

def target (a : Label x q) : Vec q κ := point x q a.val

omit [Fintype α] [DecidableEq κ] [Nonempty κ] in
theorem label_dist (a b : Label x q) :
    dist a b = dist (target x q a) (target x q b) := rfl

def bmap (w : W x L q) : Vec q κ := fullLift x L q w.val

theorem bmap_lipschitz : LipschitzWith 1 (bmap x L q) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, WeightedBlock.cube_dist]
  exact fullLift_contraction x L q u.val v.val

def fiberEmbed (a : Label x q) (u : PointFiber x L a.val) : W x L q :=
  ⟨torusEmbed L u.val⟩

def μ (a : Label x q) (w : W x L q) : ℝ := mass (fiberEmbed x L q a) w

omit [Nonempty κ] [Fact (1≤q)] in
theorem μ_nonneg (a : Label x q) (w : W x L q) : 0≤μ x L q a w :=
  mass_nonneg _ _

omit [Nonempty κ] [Fact (1≤q)] in
theorem μ_sum_one (a : Label x q) : ∑ w, μ x L q a w = 1 := by
  letI := pointFiber_nonempty x L a.val
  exact mass_sum_one _

omit [Nonempty κ] [Fact (1≤q)] in
theorem μ_fiber (hx : ∀ a j, x a j≤L) (a : Label x q) (w : W x L q)
    (hw : μ x L q a w ≠ 0) : bmap x L q w = target x q a := by
  obtain ⟨u,hu⟩ := mass_support _ _ hw
  rw [← hu]
  exact fullLift_fiber x L q hx a.val u

/-- The identity also handles repeated labels with identical coordinates. -/
def matching (a b : Label x q) : PointFiber x L a.val ≃ PointFiber x L b.val := by
  classical
  by_cases h : x a.val=x b.val
  · exact fiberTranslation (modColumns x L) _ _ 0 (by
      funext j
      have hj := congrFun h j
      simp [projection, residue, hj])
  · exact pairMatching x L a.val b.val h

omit [Nonempty κ] in
theorem matching_dist (a b : Label x q) (u : PointFiber x L a.val) :
    dist (fiberEmbed x L q a u) (fiberEmbed x L q b (matching x L q a b u)) = dist a b := by
  classical
  by_cases h : x a.val=x b.val
  · simp only [matching, dif_pos h]
    have hh : (fiberEmbed x L q b
        (fiberTranslation (modColumns x L) (residue x L a.val) (residue x L b.val) 0 (by
          funext j
          have hj := congrFun h j
          simp [projection, residue, hj]) u))
        = fiberEmbed x L q a u := by
      apply (WeightedBlock.equiv L (weights q (columns x))).injective
      change torusEmbed L (u.val+0) = torusEmbed L u.val
      rw [add_zero]
    rw [hh, dist_self, label_dist]
    have ht : target x q a=target x q b := by
      unfold target point
      rw [h]
    rw [ht, dist_self]
  · simp only [matching, dif_neg h]
    rw [WeightedBlock.cube_dist, label_dist]
    exact pairMatching_exact x L q a.val b.val h u

omit [Nonempty κ] in
theorem μ_coupled (a b : Label x q) : ∃ γ : W x L q × W x L q → ℝ,
    (∀ z, 0≤γ z) ∧ (∀ u, ∑ v, γ (u,v)=μ x L q a u) ∧
    (∀ v, ∑ u, γ (u,v)=μ x L q b v) ∧
    Sampling.expect γ (fun uv => dist uv.1 uv.2) ≤ dist a b := by
  letI := pointFiber_nonempty x L a.val
  let e := matching x L q a b
  let f := fiberEmbed x L q a
  let g := fiberEmbed x L q b ∘ e
  refine ⟨coupling f g, coupling_nonneg _ _, coupling_row _ _, ?_, ?_⟩
  · intro v
    rw [coupling_col]
    exact mass_equiv _ e v
  · rw [coupling_cost f g dist (dist a b) (matching_dist x L q a b)]

omit [Nonempty κ] [NeZero (2*L)] in
theorem cube_diameter_bound : ∀ u v : W x L q,
    dist u v ≤ ∑ k, weights q (columns x) k * (L:ℝ) :=
  WeightedBlock.cube_diameter L (weights q (columns x))

omit [Nonempty κ] in
/-- All the premises of the sampling lower-limit theorem are supplied
by the actual lattice lift and uniform matchings. -/
theorem lattice_sampling_bound {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (U : Vec q κ →L[ℝ] Z) (hx : ∀ a j, x a j≤L) (p : ℝ) (hp : 1≤p) :
    Summing.piLExtended (U ∘ target x q) p ≤
      liminf (fun n : ℕ => Summing.piLExtended
        (Sampling.averageMap (m := n+1) (U ∘ bmap x L q)) p) atTop := by
  apply Sampling.sampling_piLExtended_le_liminf _ _ (μ x L q) (μ_nonneg x L q)
    (μ_sum_one x L q) (fun a w hw => congrArg U (μ_fiber x L q hx a w hw))
    (∑ k, weights q (columns x) k * (L:ℝ)) _ (cube_diameter_bound x L q)
    (μ_coupled x L q) p hp
  exact Finset.sum_nonneg fun k _ => mul_nonneg (basis_weight_pos x q k).le (by positivity)

end FarmerJohnson.LatticeSampling

#print axioms FarmerJohnson.LatticeSampling.bmap_lipschitz
#print axioms FarmerJohnson.LatticeSampling.μ_sum_one
#print axioms FarmerJohnson.LatticeSampling.μ_fiber
#print axioms FarmerJohnson.LatticeSampling.matching_dist
#print axioms FarmerJohnson.LatticeSampling.μ_coupled
#print axioms FarmerJohnson.LatticeSampling.lattice_sampling_bound
