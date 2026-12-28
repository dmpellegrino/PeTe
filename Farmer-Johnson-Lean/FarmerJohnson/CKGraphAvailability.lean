import FarmerJohnson.CKGraphMetricBridge
import FarmerJohnson.CKTestingEquality
import FarmerJohnson.CKSmoothAllFailure

/-! Deduct every testing and smooth-C(K) conclusion from the compact
metric graph realizations. The only geometric availability premise is
explicitly separated; no abstract test-map or tube-retraction premise
remains. -/
open scoped BigOperators ENNReal ContDiff
open Set
namespace FarmerJohnson.CK
noncomputable section
universe u

/-- Compact metric graph realizations with arbitrary local-tree radius
a and vertical length δ. The common expansion factor q may depend on
the finite label set but not a or δ; B bounds the labels and graph map. -/
def MetricGraphRealizationAvailable (X : Type u) [NormedAddCommGroup X] : Prop :=
  ∀ s : Set X, s.Finite → (0:X) ∈ s → (∃ x ∈ s, x ≠ 0) →
    ∃ q : ℝ, 1 < q ∧ ∀ a δ B : ℝ, 0 < a → 0 < δ → 0 ≤ B →
      (∀ x : s, ‖x.val‖ ≤ B) →
      ∃ (G : Type u) (gmetric : MetricSpace G),
        letI := gmetric
        ∃ (_gcompact : CompactSpace G), Nonempty (MetricGraphRealization (fun x : s => x.val) G a δ q B)

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem fiber_sup_tests_of_metric_graph_availability (hgraph : MetricGraphRealizationAvailable X) :
    FiberSupTestAvailable X := by
  classical
  intro s hs h0 hn
  obtain ⟨q,hq,hP⟩ := hgraph s hs h0 hn
  refine ⟨q,hq,?_⟩
  intro η δ hη hδ
  letI : Fintype s := hs.fintype
  let B : ℝ := ∑ x : s, ‖x.val‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun x _ => norm_nonneg x.val
  have hlabels (x : s) : ‖x.val‖ ≤ B := Finset.single_le_sum
    (fun y _ => norm_nonneg y.val) (Finset.mem_univ x)
  let ρ : ℝ := (B+1)/η
  have hρ : 0 < ρ := div_pos (by linarith) hη
  have hρeq : η*ρ = B+1 := by
    dsimp [ρ]
    field_simp
  have hcut : B/ρ ≤ η := (div_le_iff₀ hρ).mpr (by rw [hρeq]; linarith)
  let a : ℝ := (1+η)*(2*((1+η)+1)/((1+η)-1)+1)*ρ
  have ha : 0 < a := by
    dsimp [a]
    have hden : 0 < (1+η)-1 := by linarith
    positivity
  obtain ⟨G,gmetric,hG⟩ := hP a δ B ha hδ hB hlabels
  letI : MetricSpace G := gmetric
  obtain ⟨gcompact,⟨P⟩⟩ := hG
  letI : CompactSpace G := gcompact
  exact graph_realisaton_to_fiber_sup_test ⟨0,h0⟩ rfl ρ B η δ q hρ hB hη hcut P

variable {Y K : Type*} [PseudoMetricSpace Y]
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]

theorem finite_sup_norm_testing_of_metric_graphs (T : X → Y) (p : ℝ) (hp : 1 ≤ p)
    (hgraphs : MetricGraphRealizationAvailable X) :
    Summing.piLExtended T p = finiteSupNormTestSup T p :=
  finite_sup_norm_testing_of_graphs T p hp (fiber_sup_tests_of_metric_graph_availability hgraphs)

theorem ck_testing_of_metric_graphs (T : X → Y) (p : ℝ) (hp : 1 ≤ p)
    (hgraphs : MetricGraphRealizationAvailable X) :
    Summing.piLExtended T p = ckTestSup K T p :=
  ck_testing_of_graphs T p hp (fiber_sup_tests_of_metric_graph_availability hgraphs)

variable [CompleteSpace X]

/-- Smooth compact-range C(K) failure from graph geometry and the
identity's Dvoretzky--Rogers nonsummability. -/
theorem exists_ck_smooth_all_failure_of_metric_graphs
    (hgraphs : MetricGraphRealizationAvailable X)
    (htop : ∀ j : ℕ, Summing.piLExtended (id : X → X) ((j:ℝ)+1) = ⊤) :
    ∃ F : C(K,ℝ) → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (range F)) ∧ ∀ p : ℝ, 1 ≤ p → Summing.piLExtended F p = ⊤ :=
  exists_ck_smooth_all_failure_of_graphs (fiber_sup_tests_of_metric_graph_availability hgraphs) htop

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
/-- Concrete Hilbert target; the graph geometry is the only availability
hypothesis, and nonsummability of ℓ₂ was proved directly. -/
theorem exists_ck_to_realL2_smooth_all_failure_of_metric_graphs
    (hgraphs : MetricGraphRealizationAvailable HilbertFailure.RealL2) :
    ∃ F : C(K,ℝ) → HilbertFailure.RealL2, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (range F)) ∧ ∀ p : ℝ, 1 ≤ p → Summing.piLExtended F p = ⊤ :=
  exists_ck_to_realL2_smooth_all_failure (fiber_sup_tests_of_metric_graph_availability hgraphs)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.fiber_sup_tests_of_metric_graph_availability
#print axioms FarmerJohnson.CK.finite_sup_norm_testing_of_metric_graphs
#print axioms FarmerJohnson.CK.ck_testing_of_metric_graphs
#print axioms FarmerJohnson.CK.exists_ck_smooth_all_failure_of_metric_graphs
#print axioms FarmerJohnson.CK.exists_ck_to_realL2_smooth_all_failure_of_metric_graphs
