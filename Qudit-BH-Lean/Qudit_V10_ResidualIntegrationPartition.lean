/- Combinatorial classification of residual supports by evaluated blocks. -/
import Qudit_V10_ResidualIntegrationComplement

open scoped BigOperators
open Finset
namespace QuditResidualIntegration
open Classical QuditBlockReduction
noncomputable section
attribute [local instance 10000] decEqUniform
variable {V : Type*} [Fintype V] {d : ℕ}

def missingBlocks (blk : V → Fin d) (R : Finset V) : Finset (Fin d) :=
  Finset.univ \ R.image blk

def evalSites (blk : V→Fin d) (M : Finset (Fin d)) : Finset V :=
  Finset.univ.filter (fun v => blk v ∈ M)

theorem subset_retained (blk : V→Fin d) (R S : Finset V)
    (hRS : R ⊆ S) (hS : retained S blk) : retained R blk := by
  intro x y h
  apply Subtype.ext
  have he := hS (a₁ := ⟨x.val,hRS x.property⟩) (a₂ := ⟨y.val,hRS y.property⟩) h
  exact congrArg (fun z : ↥S => z.val) he

theorem missingBlocks_card (blk : V→Fin d) (R : Finset V)
    (hR : retained R blk) : (missingBlocks blk R).card = d - R.card := by
  have hi : Set.InjOn blk R := by
    intro a ha b hb he
    exact congrArg Subtype.val (hR (a₁:=⟨a,ha⟩) (a₂:=⟨b,hb⟩) he)
  rw [missingBlocks,Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    Finset.card_image_of_injOn hi]

/-- A residual R contained in a transversal support S uniquely determines
    the blocks to be cleared; deleting exactly those blocks gives R. -/
theorem delete_missing_eq (blk : V→Fin d) (R S : Finset V)
    (hRS : R ⊆ S) (hS : retained S blk) :
    S \ evalSites blk (missingBlocks blk R) = R := by
  ext w
  constructor
  · intro hw
    obtain ⟨hws,hwe⟩ := Finset.mem_sdiff.mp hw
    have hx : blk w ∈ R.image blk := by
      by_contra h
      exact hwe (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩)
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hx
    have hh := hS (a₁:=⟨r,hRS hr⟩) (a₂:=⟨w,hws⟩) he
    have he' : r = w := congrArg Subtype.val hh
    exact he' ▸ hr
  · intro hw
    refine Finset.mem_sdiff.mpr ⟨hRS hw,?_⟩
    intro he
    have hm := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2).2
    exact hm (Finset.mem_image.mpr ⟨w,hw,rfl⟩)

/-- Summing the bound over all missing-block classes costs at most 2^d. -/
theorem sum_missing_bound {I : Type*} [Fintype I]
    (blk : V→Fin d) (R : I→Finset V) (a : I→ℝ) (M : ℝ)
    (h : ∀ B : Finset (Fin d), (∑ i, if missingBlocks blk (R i) = B then a i else 0) ≤ M) :
    (∑ i, a i) ≤ (2:ℝ)^d * M := by
  have hh := QuditExponentAveraging.sum_partition_bound
    (fun i => missingBlocks blk (R i)) a M h
  simpa only [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hh

end
end QuditResidualIntegration
#print axioms QuditResidualIntegration.missingBlocks_card
#print axioms QuditResidualIntegration.delete_missing_eq
#print axioms QuditResidualIntegration.sum_missing_bound
