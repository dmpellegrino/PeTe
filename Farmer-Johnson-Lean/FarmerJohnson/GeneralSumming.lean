import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic

/-! The general weighted Lipschitz p-summing tests. McShane extension
gives equality of scalar suprema on every isometric subset, and all
finite subsets together determine the admissible constants. -/
open scoped BigOperators
namespace FarmerJohnson.Summing
variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

theorem extend_real_subtype (s : Set α) (g : s → ℝ) (hg : LipschitzWith 1 g) :
    ∃ G : α → ℝ, LipschitzWith 1 G ∧ ∀ x : s, G x.val = g x := by
  classical
  let f : α → ℝ := fun x => if h : x ∈ s then g ⟨x,h⟩ else 0
  have hf : LipschitzOnWith 1 f s := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa only [f, dif_pos hx, dif_pos hy, Subtype.dist_eq] using hg.dist_le_mul ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨G, hG, he⟩ := hf.extend_real
  refine ⟨G, hG, ?_⟩
  intro x
  have H := he x.property
  simpa only [f, dif_pos x.property, Subtype.eta] using H.symm

theorem restrict_real_subtype (s : Set α) (G : α → ℝ) (hG : LipschitzWith 1 G) :
    LipschitzWith 1 (fun x : s => G x.val) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact hG.dist_le_mul x.val y.val

noncomputable def poweredNumerator {ι : Type*} [Fintype ι]
    (S : α → β) (u v : ι → α) (w : ι → ℝ) (p : ℝ) : ℝ :=
  ∑ i, w i * Real.rpow (dist (S (u i)) (S (v i))) p

noncomputable def poweredScalarSum {ι : Type*} [Fintype ι]
    (u v : ι → α) (w : ι → ℝ) (p : ℝ) (g : α → ℝ) : ℝ :=
  ∑ i, w i * Real.rpow |g (u i)-g (v i)| p

/-- Scalar values after transformation of the powered sum by φ. -/
def scalarValues {ι : Type*} [Fintype ι]
    (u v : ι → α) (w : ι → ℝ) (p : ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  Set.range (fun g : {g : α → ℝ // LipschitzWith 1 g} =>
    φ (poweredScalarSum u v w p g.val))

noncomputable def poweredDenominator {ι : Type*} [Fintype ι]
    (u v : ι → α) (w : ι → ℝ) (p : ℝ) : ℝ :=
  sSup (scalarValues u v w p id)

noncomputable def ordinaryDenominator {ι : Type*} [Fintype ι]
    (u v : ι → α) (w : ι → ℝ) (p : ℝ) : ℝ :=
  sSup (scalarValues u v w p (fun r => Real.rpow r (1/p)))

theorem scalarValues_subtype {ι : Type*} [Fintype ι]
    (s : Set α) (u v : ι → s) (w : ι → ℝ) (p : ℝ) (φ : ℝ → ℝ) :
    scalarValues u v w p φ =
      scalarValues (fun i => (u i).val) (fun i => (v i).val) w p φ := by
  ext r
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨G, hG, he⟩ := extend_real_subtype s g.val g.property
    refine ⟨⟨G,hG⟩, ?_⟩
    change φ (poweredScalarSum (fun i => (u i).val) (fun i => (v i).val) w p G) =
      φ (poweredScalarSum u v w p g.val)
    apply congrArg φ
    unfold poweredScalarSum
    simp only [he]
  · rintro ⟨G, rfl⟩
    let g : s → ℝ := fun x => G.val x.val
    exact ⟨⟨g, restrict_real_subtype s G.val G.property⟩, rfl⟩

theorem poweredDenominator_subtype {ι : Type*} [Fintype ι]
    (s : Set α) (u v : ι → s) (w : ι → ℝ) (p : ℝ) :
    poweredDenominator u v w p =
      poweredDenominator (fun i => (u i).val) (fun i => (v i).val) w p := by
  unfold poweredDenominator
  rw [scalarValues_subtype]

theorem ordinaryDenominator_subtype {ι : Type*} [Fintype ι]
    (s : Set α) (u v : ι → s) (w : ι → ℝ) (p : ℝ) :
    ordinaryDenominator u v w p =
      ordinaryDenominator (fun i => (u i).val) (fun i => (v i).val) w p := by
  unfold ordinaryDenominator
  rw [scalarValues_subtype]

def TestAdmissible (S : α → β) (p C : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (u v : Fin k → α) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) →
    φ (poweredNumerator S u v w p) ≤ C * sSup (scalarValues u v w p φ)

def PoweredAdmissible (S : α → β) (p C : ℝ) : Prop :=
  TestAdmissible S p C id

def Admissible (S : α → β) (p C : ℝ) : Prop :=
  TestAdmissible S p C (fun r => Real.rpow r (1/p))

def IsLipschitzPSumming (S : α → β) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ Admissible S p C

noncomputable def piL (S : α → β) (p : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ Admissible S p C}

theorem testAdmissible_restrict (S : α → β) (p C : ℝ) (φ : ℝ → ℝ)
    (h : TestAdmissible S p C φ) (s : Set α) :
    TestAdmissible (fun x : s => S x.val) p C φ := by
  intro k u v w hw
  rw [scalarValues_subtype]
  exact h k (fun i => (u i).val) (fun i => (v i).val) w hw

theorem testAdmissible_iff_finite_subsets (S : α → β) (p C : ℝ) (φ : ℝ → ℝ) :
    TestAdmissible S p C φ ↔ ∀ s : Set α, s.Finite →
      TestAdmissible (fun x : s => S x.val) p C φ := by
  constructor
  · exact fun h s _ => testAdmissible_restrict S p C φ h s
  · intro h k u v w hw
    let s : Set α := Set.range u ∪ Set.range v
    have hs : s.Finite := (Set.finite_range u).union (Set.finite_range v)
    let u' : Fin k → s := fun i => ⟨u i, Or.inl ⟨i,rfl⟩⟩
    let v' : Fin k → s := fun i => ⟨v i, Or.inr ⟨i,rfl⟩⟩
    have H := h s hs k u' v' w hw
    rw [scalarValues_subtype] at H
    exact H

theorem poweredAdmissible_iff_finite_subsets (S : α → β) (p C : ℝ) :
    PoweredAdmissible S p C ↔ ∀ s : Set α, s.Finite →
      PoweredAdmissible (fun x : s => S x.val) p C :=
  testAdmissible_iff_finite_subsets S p C id

theorem admissible_iff_finite_subsets (S : α → β) (p C : ℝ) :
    Admissible S p C ↔ ∀ s : Set α, s.Finite →
      Admissible (fun x : s => S x.val) p C :=
  testAdmissible_iff_finite_subsets S p C (fun r => Real.rpow r (1/p))

end FarmerJohnson.Summing

#print axioms FarmerJohnson.Summing.extend_real_subtype
#print axioms FarmerJohnson.Summing.restrict_real_subtype
#print axioms FarmerJohnson.Summing.scalarValues_subtype
#print axioms FarmerJohnson.Summing.poweredDenominator_subtype
#print axioms FarmerJohnson.Summing.ordinaryDenominator_subtype
#print axioms FarmerJohnson.Summing.testAdmissible_restrict
#print axioms FarmerJohnson.Summing.testAdmissible_iff_finite_subsets
#print axioms FarmerJohnson.Summing.poweredAdmissible_iff_finite_subsets
#print axioms FarmerJohnson.Summing.admissible_iff_finite_subsets
