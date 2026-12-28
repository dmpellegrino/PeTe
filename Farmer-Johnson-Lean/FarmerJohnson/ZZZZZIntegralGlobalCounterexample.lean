import FarmerJohnson.ZZZZIntegralFlux
import FarmerJohnson.IntegralScaledDomination
import FarmerJohnson.IntegralGraphRadial
import FarmerJohnson.IntegralExtensionObstruction

/-! Actual compact countable wedge of finite sign-cube graph targets.
The dimension is chosen to be a fourth power so the extension costs
grow at least linearly. No flux or smoothing assumptions remain. -/
open scoped BigOperators NNReal ENNReal Topology
open Filter MeasureTheory
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000
namespace FarmerJohnson.IntegralBlock
open GrothTrace
noncomputable section

def obstructionDim (j : ℕ) : ℕ := (j+2)^4

def obstructionRadius (j : ℕ) : ℝ := (Real.sqrt (Real.sqrt (obstructionDim j)))⁻¹

theorem obstructionDim_ge (j : ℕ) : 16 ≤ obstructionDim j := by
  unfold obstructionDim
  have h := Nat.pow_le_pow_left (show 2 ≤ j+2 by omega) 4
  exact h

theorem obstruction_fourth_root (j : ℕ) :
    Real.sqrt (Real.sqrt (obstructionDim j)) = (j:ℝ)+2 := by
  have h : (0:ℝ) ≤ (j:ℝ)+2 := by positivity
  unfold obstructionDim
  push_cast
  rw [show ((j:ℝ)+2)^4 = (((j:ℝ)+2)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq h]

theorem obstructionRadius_pos (j : ℕ) : 0 < obstructionRadius j := by
  rw [obstructionRadius,obstruction_fourth_root]
  positivity

theorem obstructionRadius_le_half (j : ℕ) : obstructionRadius j ≤ 1/2 := by
  rw [obstructionRadius,obstruction_fourth_root,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) j])

abbrev ObsE (j : ℕ) := SignCube (obstructionDim j) → ℝ

abbrev ObsNets := ∀ j : ℕ, Finset (L1Vec (obstructionDim j))

def obsV (s : ObsNets) (j : ℕ) (a : s j) (i : Fin (obstructionDim j)) : ℝ := a.val i

abbrev ObsTarget (s : ObsNets) (j : ℕ) : Type := GraphTarget (obsV s j) (obstructionRadius j)

def obsE (s : ObsNets) (j : ℕ) (a : s j) : ObsE j := signEmbedding (obsV s j a)

def obsF (s : ObsNets) (j : ℕ) (a : s j) : ObsTarget s j := graphBlockMap (obsV s j) (obstructionRadius j) a

def obsScale (s : ObsNets) (j : ℕ) : ℝ :=
  (1/((j:ℝ)+1))/(1+∑ a : s j, ‖obsE s j a‖)

theorem obsScale_pos (s : ObsNets) (j : ℕ) : 0 < obsScale s j := by unfold obsScale; positivity

theorem obsScale_radius (s : ObsNets) (j : ℕ) (a : s j) :
    ‖obsScale s j • obsE s j a‖ ≤ 1/((j:ℝ)+1) := by
  rw [norm_smul,Real.norm_of_nonneg (obsScale_pos s j).le,obsScale]
  have h : ‖obsE s j a‖ ≤ 1+∑ b : s j, ‖obsE s j b‖ := by
    have h := Finset.single_le_sum (f:=fun b:s j => ‖obsE s j b‖)
      (fun b _ => norm_nonneg _) (Finset.mem_univ a)
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem obsE_dist (s : ObsNets) (j : ℕ) (a b : s j) :
    dist (obsE s j a) (obsE s j b) = dist a b := by
  rw [obsE,obsE,signEmbedding_dist,Subtype.dist_eq,PiLp.dist_eq_of_L1]
  rfl

theorem obsE_inj (s : ObsNets) (j : ℕ) : Function.Injective (obsE s j) := by
  intro a b h
  apply dist_eq_zero.mp
  rw [← obsE_dist s j a b,h,dist_self]

theorem obsE_norm_ge_one (s : ObsNets)
    (hs : ∀ j x, x ∈ s j → ‖oneToTwo (obstructionDim j) x‖=1) (j : ℕ) (a : s j) :
    1 ≤ ‖obsE s j a‖ := by
  have h := l2_distance_le_l1 a.val 0
  rw [map_zero,dist_zero_right,dist_zero_right,hs j a.val a.property,PiLp.norm_eq_of_L1] at h
  rw [obsE,signEmbedding_norm]
  simpa [Real.norm_eq_abs,obsV] using h

def obsSet (s : ObsNets) : Set (cZeroBlocks (E:=ObsE)) := wedgeSet (obsScale s) (obsE s)
def obsMap (s : ObsNets) : obsSet s → lp (ObsTarget s) 2 := wedgeMap (obsScale s) (obsE s) (obsF s)

theorem obsSet_compact_countable (s : ObsNets) :
    IsCompact (obsSet s) ∧ (obsSet s).Countable :=
  wedgeSet_compact_countable (obsScale s) (obsE s) (fun j => 1/((j:ℝ)+1))
    tendsto_one_div_add_atTop_nhds_zero_nat (obsScale_radius s) (fun _ => by positivity)

theorem obsMap_summing (s : ObsNets)
    (hs : ∀ j x, x ∈ s j → ‖oneToTwo (obstructionDim j) x‖=1)
    (hsep : ∀ j x, x ∈ s j → ∀ y, y ∈ s j → x ≠ y → obstructionRadius j ≤ dist x y) :
    Summing.piLExtended (obsMap s) 1 ≤ ENNReal.ofReal 16 := by
  classical
  have he : Function.Injective (wedgePoint (obsScale s) (obsE s)) :=
    wedgePoint_injective _ (obsScale_pos s) _ (obsE_inj s) (fun j a h => by
      have H := obsE_norm_ge_one s hs j a
      rw [h,norm_zero] at H; norm_num at H)
  apply wedgeMap_summing (Ω:=fun j => Tests (s j) (obstructionDim j)) (obsScale s)
    (obsScale_pos s) (obsE s) he (obsF s) (fun j => weight (obstructionDim j))
    (fun j => test (obsV s j) (obstructionRadius j))
    (fun j => weight_nonneg) (fun j => weight_total)
  · intro j ω a
    apply graph_test_radial _ _ (obstructionRadius_pos j).le
    rw [← signEmbedding_norm,← obsE]
    linarith [obstructionRadius_le_half j,obsE_norm_ge_one s hs j a]
  · intro j ω a b
    have hdist : ∀ a b : s j, dist a b = ∑ i, |obsV s j a i-obsV s j b i| := by
      intro a b
      rw [Subtype.dist_eq,PiLp.dist_eq_of_L1]
      rfl
    have hse : ∀ a b : s j, a ≠ b → obstructionRadius j ≤ dist a b := by
      intro a b hne
      exact hsep j a.val a.property b.val b.property (fun hh => hne (Subtype.ext hh))
    have h := (test_contraction (obsV s j) (obstructionRadius j) (obstructionRadius_pos j).le hdist hse ω).dist_le_mul a b
    simpa [Real.dist_eq,obsE_dist s j] using h
  · intro j a b
    exact graph_pair_domination (obsV s j) (obstructionRadius j) (obstructionRadius_pos j).le a b
  · intro j a
    exact graph_radial_domination (obsV s j) (obstructionRadius j) (obstructionRadius_pos j).le a

theorem obsMap_no_extension (s : ObsNets)
    (hs : ∀ j x, x ∈ s j → ‖oneToTwo (obstructionDim j) x‖=1)
    (hcover : ∀ j x, ‖oneToTwo (obstructionDim j) x‖=1 → ∃ y ∈ s j, dist x y < obstructionRadius j) :
    ¬ ∃ F : cZeroBlocks (E:=ObsE) → lp (ObsTarget s) 2, ∃ L : ℝ≥0,
      LipschitzWith L F ∧ ∀ a : obsSet s, F a = obsMap s a := by
  classical
  have he : Function.Injective (wedgePoint (obsScale s) (obsE s)) :=
    wedgePoint_injective _ (obsScale_pos s) _ (obsE_inj s) (fun j a h => by
      have H := obsE_norm_ge_one s hs j a
      rw [h,norm_zero] at H; norm_num at H)
  have hm : ∀ j (a : s j), cZeroInsert j (obsScale s j • obsE s j a) ∈ obsSet s :=
    fun j a => ⟨some ⟨j,a⟩,rfl⟩
  have hT : ∀ j (a : s j), obsMap s ⟨cZeroInsert j (obsScale s j • obsE s j a), hm j a⟩ j =
      obsScale s j • obsF s j a := by
    intro j a
    change obsMap s (wedgeEncode (obsScale s) (obsE s) (some ⟨j,a⟩)) j = _
    rw [obsMap,wedgeMap_encode _ _ _ he]
    change lp.single (E:=ObsTarget s) 2 j (obsScale s j • obsF s j a) j = _
    exact lp.single_apply_self (E:=ObsTarget s) _ _ _
  refine scaled_blocks_no_extension (obsScale s) (obsScale_pos s) (obsE s) (obsF s)
    (obsSet s) (obsMap s) hm hT ?_
  intro L
  obtain ⟨j,hj⟩ := exists_nat_gt ((L:ℝ)*514)
  refine ⟨j,?_⟩
  rintro ⟨G,hG,hext⟩
  have h := graph_net_extension_growth128_smooth (obstructionDim j) (obstructionDim_ge j)
      (s j) (hs j) (hcover j) G L hG hext (smoothUnitBallFluxTracePrinciple _)
  rw [obstruction_fourth_root] at h
  linarith

/-- Compact countable actual graph blocks with bounded summing norm,
cotype two target, and no global Lipschitz extension. -/
theorem exists_global_graph_obstruction :
    ∃ s : ObsNets, IsCompact (obsSet s) ∧ (obsSet s).Countable ∧
      Summing.piLExtended (obsMap s) 1 ≤ ENNReal.ofReal 16 ∧
      (∀ (n : ℕ) (x : Fin n → lp (ObsTarget s) 2),
        ∑ i, ‖x i‖^2 ≤ 36 * (((2:ℝ)^n)⁻¹ *
          ∑ r : Fin n → Bool, ‖∑ i, Rademacher.sign (r i) • x i‖^2)) ∧
      ¬ ∃ F : cZeroBlocks (E:=ObsE) → lp (ObsTarget s) 2, ∃ L : ℝ≥0,
        LipschitzWith L F ∧ ∀ a : obsSet s, F a = obsMap s a := by
  classical
  choose s hs hsep hcover using fun j : ℕ =>
    euclidean_sphere_net (obstructionDim j) (obstructionRadius j) (obstructionRadius_pos j)
  refine ⟨s,(obsSet_compact_countable s).1,(obsSet_compact_countable s).2,
    obsMap_summing s hs hsep,?_,obsMap_no_extension s hs hcover⟩
  intro n x
  exact global_graph_cotype (fun j => (s j : Type)) obstructionDim (obsV s)
    obstructionRadius (fun j => (obstructionRadius_pos j).le) x

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.obstructionDim_ge
#print axioms FarmerJohnson.IntegralBlock.obstruction_fourth_root
#print axioms FarmerJohnson.IntegralBlock.obstructionRadius_pos
#print axioms FarmerJohnson.IntegralBlock.obstructionRadius_le_half
#print axioms FarmerJohnson.IntegralBlock.obsScale_pos
#print axioms FarmerJohnson.IntegralBlock.obsScale_radius
#print axioms FarmerJohnson.IntegralBlock.obsE_dist
#print axioms FarmerJohnson.IntegralBlock.obsE_inj
#print axioms FarmerJohnson.IntegralBlock.obsE_norm_ge_one
#print axioms FarmerJohnson.IntegralBlock.obsSet_compact_countable
#print axioms FarmerJohnson.IntegralBlock.obsMap_summing
#print axioms FarmerJohnson.IntegralBlock.obsMap_no_extension
#print axioms FarmerJohnson.IntegralBlock.exists_global_graph_obstruction
