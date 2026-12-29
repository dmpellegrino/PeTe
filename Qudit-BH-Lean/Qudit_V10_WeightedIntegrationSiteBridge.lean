/- Reindexing the concrete estimate onto standard all-site coefficient arrays. -/
import Qudit_V10_WeightedIntegrationReindex
import Qudit_V10_WeightedIntegrationComplexParts
open scoped BigOperators InnerProductSpace
namespace QuditWeightedIntegration
open Classical QuditBlockTrace QuditVacuum62 QuditWeightedConcrete QuditExponentSelection
open QuditLemma61 QuditLemma61.Stage2 QuditLemma61.Stage3
noncomputable section
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "W" => BW ν m r
local notation "G" => Supports ν r
local notation "Site" => ν → Option (Fin m)

def Transversal (blk : ν → Fin r) (s : Site) : Prop :=
  ∀ j : Fin r, OneInBlock (fiber blk j) s

theorem padded_to_site_sum {E : Type*} [AddCommMonoid E] (blk : ν → Fin r)
    (p : Site → E) (hp : ∀ s, ¬ Transversal blk s → p s = 0) :
    (∑ w : W, if Valid blk w then p (siteLetterFin blk w) else 0) = ∑ s : Site, p s := by
  rw [reindex_sum blk _ (fun w hv => if_neg hv)]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s : Site => ∀ j : Fin r, OneInBlock (fiber blk j) s)]
  have hz : ∑ s : {s : Site // ¬ ∀ j : Fin r, OneInBlock (fiber blk j) s}, p s.val = 0 :=
    Finset.sum_eq_zero (fun s _ => hp s.val s.property)
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro s _
  rw [if_pos ((validWordEquiv blk).symm s).property]
  have h : siteLetterFin blk ((validWordEquiv blk).symm s).val = s.val :=
    congrArg Subtype.val ((validWordEquiv blk).apply_symm_apply s)
  rw [h]

def siteSupport (s : Site) : Finset ν := Finset.univ.filter (fun v => s v ≠ none)

def siteGroupNorm (a : Site → ℂ) (S : G) : ℝ :=
  Real.sqrt (∑ s : Site, if siteSupport s = S.val then ‖a s‖^2 else 0)

/-- The coefficient support energies are unchanged by the padded word index. -/
theorem groupNorm_reindex (blk : ν → Fin r) (a : Site → ℂ)
    (ha : ∀ s, ¬ Transversal blk s → a s = 0) (S : G) :
    groupNormComplex blk (fun w => a (siteLetterFin blk w)) S = siteGroupNorm a S := by
  unfold groupNormComplex siteGroupNorm
  congr 1
  let p : Site → ℝ := fun s => if siteSupport s = S.val then ‖a s‖^2 else 0
  have hp : ∀ s, ¬ Transversal blk s → p s = 0 := by
    intro s hs
    simp [p,ha s hs]
  rw [← padded_to_site_sum blk p hp]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hv : Valid blk w
  · simp only [pad_valid _ _ _ hv,if_pos hv,wordSupport_letterFin,p,siteSupport]
  · simp [pad,hv]

theorem operator_reindex {E : Type*} [AddCommMonoid E] [SMulWithZero ℂ E]
    (blk : ν → Fin r) (a : Site → ℂ) (ha : ∀ s, ¬ Transversal blk s → a s = 0)
    (T : Site → E) :
    (∑ w : W, pad blk (fun w => a (siteLetterFin blk w)) w • T (siteLetterFin blk w)) =
      ∑ s : Site, a s • T s := by
  rw [← padded_to_site_sum blk (fun s => a s • T s) (fun s hs => by simp [ha s hs])]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hv : Valid blk w <;> simp [pad,hv]

#print axioms padded_to_site_sum
#print axioms groupNorm_reindex
#print axioms operator_reindex
end
end QuditWeightedIntegration
