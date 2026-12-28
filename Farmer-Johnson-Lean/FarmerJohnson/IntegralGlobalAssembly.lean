import FarmerJohnson.IntegralBlockAssembly
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {J : Type*} {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Only finitely many block laws are needed for any finite test. -/
theorem arbitrary_wedge_summing (T : X → Y) (lab : X → J)
    (g : ∀ j, Ω j → X → ℝ) (R : X → ℝ)
    (μ : ∀ j, Ω j → ℝ) (hμ : ∀ j a, 0 ≤ μ j a) (hprob : ∀ j, ∑ a, μ j a=1)
    (hR : ∀ x (a : Ω (lab x)), |g (lab x) a x| ≤ R x)
    (hs : ∀ j (a : Ω j) x y, lab x=j → lab y=j → |g j a x-g j a y| ≤ dist x y)
    (hc : ∀ x y, lab x≠lab y → max (R x) (R y) ≤ dist x y)
    (hS : ∀ j x y, lab x=j → lab y=j →
      dist (T x) (T y) ≤ 4 * ∑ a, μ j a * |g j a x-g j a y|)
    (hC : ∀ x y, lab x≠lab y → dist (T x) (T y) ≤
      4 * ((∑ a, μ (lab x) a * |g (lab x) a x|) +
            (∑ b, μ (lab y) b * |g (lab y) b y|))) :
    Summing.piLExtended T 1 ≤ ENNReal.ofReal 16 := by
  classical
  rw [Summing.piLExtended_eq_iSup_finite_subsets _ _ (by norm_num)]
  apply iSup_le
  intro s
  let L : Set J := lab '' s.val
  letI : Fintype L := (s.property.image lab).fintype
  let lab' (x : s.val) : L := ⟨lab x.val, ⟨x.val,x.property,rfl⟩⟩
  refine independent_wedge_summing (Ω := fun j : L => Ω j.val)
    (fun x : s.val => T x.val) lab' (fun j a x => g j.val a x.val)
    (fun x => R x.val) (fun j a => μ j.val a)
    (fun j a => hμ j.val a) (fun j => hprob j.val) (fun x a => hR x.val a)
    ?_ ?_ ?_ ?_
  · intro j a x y hx hy
    exact hs j.val a x.val y.val (congrArg Subtype.val hx) (congrArg Subtype.val hy)
  · intro x y hxy
    exact hc x.val y.val (fun he => hxy (Subtype.ext he))
  · intro j x y hx hy
    exact hS j.val x.val y.val (congrArg Subtype.val hx) (congrArg Subtype.val hy)
  · intro x y hxy
    exact hC x.val y.val (fun he => hxy (Subtype.ext he))
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.arbitrary_wedge_summing
