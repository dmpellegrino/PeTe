/- Explicit finite schedule of the blocks to be evaluated and of the surviving
   partition. Every retained d-word has a unique active site per block. -/
import Qudit_V10_ResidualIntegrationPartition
import Qudit_V10_MainIntegrationBasis
open scoped BigOperators
open Finset
namespace QuditResidualIntegration
open Classical QuditBlockReduction QuditExponentSelection QuditMainIntegration
noncomputable section
attribute [local instance 10000] QuditResidualIntegration.decEqUniform
variable {V A : Type*} [Fintype V] {d : ℕ}

def scheduledColor (M : Finset (Fin d)) (fallback : Fin d) (k : ℕ) : Fin d :=
  if h : k < M.card then ((Finset.equivFinOfCardEq (rfl : M.card = M.card)).symm ⟨k,h⟩).val else fallback

theorem scheduledColor_mem (M : Finset (Fin d)) (fallback : Fin d) (k : ℕ) (hk : k < M.card) :
    scheduledColor M fallback k ∈ M := by
  unfold scheduledColor
  rw [dif_pos hk]
  exact Subtype.property _

theorem scheduledColor_inj (M : Finset (Fin d)) (fallback : Fin d) {k l : ℕ}
    (hk : k < M.card) (hl : l < M.card)
    (h : scheduledColor M fallback k = scheduledColor M fallback l) : k = l := by
  unfold scheduledColor at h
  rw [dif_pos hk,dif_pos hl] at h
  exact congrArg Fin.val ((Finset.equivFinOfCardEq (rfl : M.card = M.card)).symm.injective (Subtype.ext h))

theorem exists_scheduledColor (M : Finset (Fin d)) (fallback : Fin d) (c : Fin d) (hc : c ∈ M) :
    ∃ k < M.card, scheduledColor M fallback k = c := by
  let k := (Finset.equivFinOfCardEq (rfl : M.card = M.card)) ⟨c,hc⟩
  refine ⟨k.val,k.isLt,?_⟩
  unfold scheduledColor
  rw [dif_pos k.isLt]
  change ((Finset.equivFinOfCardEq (rfl : M.card = M.card)).symm k).val = c
  simp [k]

def scheduledBlock (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => blk v = scheduledColor M fallback k)

theorem scheduledBlock_disjoint (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    {l k : ℕ} (hl : l < k) (hk : k < M.card) :
    Disjoint (scheduledBlock blk M fallback l) (scheduledBlock blk M fallback k) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have h₁ := (Finset.mem_filter.mp hv).2
  have h₂ := (Finset.mem_filter.mp hw).2
  exact (Nat.ne_of_lt hl) (scheduledColor_inj M fallback (hl.trans hk) hk (h₁.symm.trans h₂))

theorem scheduledBlock_clear (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d) :
    clearedSites (scheduledBlock blk M fallback) M.card = evalSites blk M := by
  ext v
  rw [mem_clearedSites]
  constructor
  · rintro ⟨k,hk,hv⟩
    have he := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ scheduledColor_mem M fallback k hk⟩
  · intro hv
    obtain ⟨k,hk,he⟩ := exists_scheduledColor M fallback (blk v) (Finset.mem_filter.mp hv).2
    exact ⟨k,hk,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩⟩

def chosenSite (blk : V→Fin d) (S : Supports V d) (hS : retained S.val blk) (c : Fin d) : ↥S.val :=
  ⟨Classical.choose ((retained_iff S.val S.property blk).mp hS c),
    (Classical.choose_spec ((retained_iff S.val S.property blk).mp hS c)).1⟩

theorem chosenSite_color (blk : V→Fin d) (S : Supports V d) (hS : retained S.val blk) (c : Fin d) :
    blk (chosenSite blk S hS c).val = c :=
  (Classical.choose_spec ((retained_iff S.val S.property blk).mp hS c)).2

theorem chosenSite_unique (blk : V→Fin d) (S : Supports V d) (hS : retained S.val blk)
    (c : Fin d) (v : V) (hv : v ∈ S.val) (hc : blk v = c) :
    v = (chosenSite blk S hS c).val := by
  exact congrArg Subtype.val (hS (a₁:=⟨v,hv⟩)
    (a₂:=chosenSite blk S hS c) (hc.trans (chosenSite_color blk S hS c).symm))

def scheduledSite (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (S : Supports V d) (hS : retained S.val blk) (k : ℕ) : ↥(scheduledBlock blk M fallback k) :=
  ⟨(chosenSite blk S hS (scheduledColor M fallback k)).val,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,chosenSite_color blk S hS _⟩⟩

theorem scheduledSite_mem (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (S : Supports V d) (hS : retained S.val blk) (k : ℕ) :
    (scheduledSite blk M fallback S hS k).val ∈ S.val :=
  (chosenSite blk S hS _).property

theorem scheduledSite_other (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (S : Supports V d) (hS : retained S.val blk) (k : ℕ)
    (v : ↥(scheduledBlock blk M fallback k)) (hv : v ≠ scheduledSite blk M fallback S hS k) :
    v.val ∉ S.val := by
  intro h
  apply hv
  apply Subtype.ext
  exact chosenSite_unique blk S hS _ v.val h (Finset.mem_filter.mp v.property).2

abbrev Survive (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d) :=
  {v : V // v ∉ clearedSites (scheduledBlock blk M fallback) M.card}

theorem survive_notMem (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (v : Survive blk M fallback) : blk v.val ∉ M := by
  intro h
  exact v.property (Eq.mpr (congrArg (fun s : Finset V => v.val ∈ s)
    (scheduledBlock_clear blk M fallback)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem survive_of_notMem (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (v : V) (h : blk v ∉ M) : v ∉ clearedSites (scheduledBlock blk M fallback) M.card := by
  rw [scheduledBlock_clear]
  simp [evalSites,h]

theorem remaining_card (M : Finset (Fin d)) : (Finset.univ \ M).card = d-M.card := by
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]

def remainingColor (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (v : Survive blk M fallback) : Fin (d-M.card) :=
  (Finset.equivFinOfCardEq (remaining_card M))
    ⟨blk v.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,survive_notMem blk M fallback v⟩⟩

theorem remainingColor_eq_iff (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (u v : Survive blk M fallback) :
    remainingColor blk M fallback u = remainingColor blk M fallback v ↔ blk u.val = blk v.val := by
  unfold remainingColor
  rw [Equiv.apply_eq_iff_eq,Subtype.mk.injEq]

/-- Exactly one surviving active vertex in each surviving block. -/
theorem survive_one (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (S : Supports V d) (hS : retained S.val blk) (c : Fin (d-M.card)) :
    ∃ v : Survive blk M fallback,
      v.val ∈ S.val ∧ remainingColor blk M fallback v = c ∧
      ∀ u : Survive blk M fallback, u.val ∈ S.val → remainingColor blk M fallback u = c → u = v := by
  let b := (Finset.equivFinOfCardEq (remaining_card M)).symm c
  let v := chosenSite blk S hS b.val
  have hb : b.val ∉ M := (Finset.mem_sdiff.mp b.property).2
  have hv : blk v.val ∉ M := by
    change blk (chosenSite blk S hS b.val).val ∉ M
    rw [chosenSite_color blk S hS b.val]
    exact hb
  let v' : Survive blk M fallback := ⟨v.val,survive_of_notMem blk M fallback _ hv⟩
  have he : remainingColor blk M fallback v' = c := by
    unfold remainingColor
    have hh : (⟨blk v'.val,by
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,survive_notMem blk M fallback v'⟩⟩ :
        ↥(Finset.univ \ M)) = b := by
      apply Subtype.ext
      exact chosenSite_color blk S hS b.val
    rw [hh]
    exact Equiv.apply_symm_apply _ _
  refine ⟨v',v.property,he,?_⟩
  intro u hu hc
  apply Subtype.ext
  exact chosenSite_unique blk S hS b.val u.val hu
    (((remainingColor_eq_iff blk M fallback u v').mp (hc.trans he.symm)).trans (chosenSite_color blk S hS b.val))

end
end QuditResidualIntegration
#print axioms QuditResidualIntegration.scheduledBlock_clear
#print axioms QuditResidualIntegration.survive_one
