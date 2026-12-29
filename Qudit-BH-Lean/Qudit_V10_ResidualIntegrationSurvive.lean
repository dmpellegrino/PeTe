/- Support transport between surviving sites and the original ambient set. -/
import Qudit_V10_ResidualIntegrationSchedule
open scoped BigOperators
open Finset
namespace QuditResidualIntegration
open Classical QuditBlockReduction QuditExponentSelection QuditMainIntegration
noncomputable section
attribute [local instance 10000] QuditResidualIntegration.decEqUniform
variable {V : Type*} [Fintype V] {d : ℕ}

def liftSet {D : Finset V} (R : Finset {v : V // v ∉ D}) : Finset V :=
  R.map ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_liftSet {D : Finset V} (R : Finset {v : V // v ∉ D}) (v : V) :
    v ∈ liftSet R ↔ ∃ u ∈ R, u.val = v := by
  simp only [liftSet,Finset.mem_map,Function.Embedding.coeFn_mk]

theorem mem_liftSet_subtype {D : Finset V} (R : Finset {v : V // v ∉ D}) (v : {v : V // v ∉ D}) :
    v.val ∈ liftSet R ↔ v ∈ R := by
  rw [mem_liftSet]
  constructor
  · rintro ⟨u,hu,h⟩
    exact (Subtype.ext h : u=v) ▸ hu
  · intro hv
    exact ⟨v,hv,rfl⟩

def liftSupport {D : Finset V} {r : ℕ} (R : Supports {v : V // v ∉ D} r) : Supports V r :=
  ⟨liftSet R.val,by rw [liftSet,Finset.card_map,R.property]⟩

theorem liftSupport_injective {D : Finset V} {r : ℕ} :
    Function.Injective (liftSupport (D:=D) (r:=r)) := by
  intro R S h
  apply Subtype.ext
  ext v
  rw [← mem_liftSet_subtype,← mem_liftSet_subtype]
  exact Iff.of_eq (congrArg (fun Q : Supports V r => v.val ∈ Q.val) h)

def restrictSet (D S : Finset V) : Finset {v : V // v ∉ D} :=
  Finset.univ.filter (fun v => v.val ∈ S)

theorem lift_restrictSet (D S : Finset V) :
    liftSet (restrictSet D S) = S \ D := by
  ext v
  rw [mem_liftSet]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).2,u.property⟩
  · intro hv
    obtain ⟨hs,hd⟩ := Finset.mem_sdiff.mp hv
    exact ⟨⟨v,hd⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩

theorem missing_disjoint (blk : V→Fin d) (R : Finset V) :
    Disjoint R (evalSites blk (missingBlocks blk R)) := by
  apply Finset.disjoint_left.mpr
  intro v hv he
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2).2 (Finset.mem_image.mpr ⟨v,hv,rfl⟩)

theorem liftSupport_exists (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (R : Supports V (d-M.card)) (hR : missingBlocks blk R.val = M) :
    ∃ Q : Supports (Survive blk M fallback) (d-M.card), liftSupport Q = R := by
  let D := clearedSites (scheduledBlock blk M fallback) M.card
  have hd : Disjoint R.val D := by
    dsimp [D]
    rw [scheduledBlock_clear,← congrArg (evalSites blk) hR]
    exact missing_disjoint blk R.val
  have he : liftSet (restrictSet D R.val) = R.val := by
    rw [lift_restrictSet,Finset.sdiff_eq_self_iff_disjoint.mpr hd]
  have hc : (restrictSet D R.val).card = d-M.card := by
    rw [← Finset.card_map (f:=⟨Subtype.val,Subtype.val_injective⟩)]
    exact congrArg Finset.card he |>.trans R.property
  exact ⟨⟨restrictSet D R.val,hc⟩,Subtype.ext he⟩

theorem survive_support_card (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (S : Supports V d) (hS : retained S.val blk) :
    (restrictSet (clearedSites (scheduledBlock blk M fallback) M.card) S.val).card = d-M.card := by
  let T := restrictSet (clearedSites (scheduledBlock blk M fallback) M.card) S.val
  let f : ↥T → Fin (d-M.card) := fun u => remainingColor blk M fallback u.val
  have hb : Function.Bijective f := by
    constructor
    · intro u v he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : ↥S.val => z.val) (hS (a₁:=⟨u.val.val,(Finset.mem_filter.mp u.property).2⟩)
        (a₂:=⟨v.val.val,(Finset.mem_filter.mp v.property).2⟩)
        ((remainingColor_eq_iff blk M fallback _ _).mp he))
    · intro c
      obtain ⟨v,hv,hc,_⟩ := survive_one blk M fallback S hS c
      exact ⟨⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩,hc⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f hb)
  simpa only [Fintype.card_coe,Fintype.card_fin,T] using hc

def survivingSupport (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (S : Supports V d) (hS : retained S.val blk) : Supports (Survive blk M fallback) (d-M.card) :=
  ⟨restrictSet _ S.val,survive_support_card blk M fallback S hS⟩

theorem lift_survivingSupport (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (S : Supports V d) (hS : retained S.val blk) :
    (liftSupport (survivingSupport blk M fallback S hS)).val = S.val \ evalSites blk M := by
  change liftSet (restrictSet (clearedSites (scheduledBlock blk M fallback) M.card) S.val) = _
  rw [lift_restrictSet,scheduledBlock_clear]

theorem surviving_eq_iff_subset (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (S : Supports V d) (hS : retained S.val blk)
    (R : Supports (Survive blk M fallback) (d-M.card))
    (hR : missingBlocks blk (liftSupport R).val = M) :
    survivingSupport blk M fallback S hS = R ↔ (liftSupport R).val ⊆ S.val := by
  constructor
  · intro h
    rw [← h,lift_survivingSupport]
    exact Finset.sdiff_subset
  · intro h
    apply liftSupport_injective
    apply Subtype.ext
    rw [lift_survivingSupport,← congrArg (evalSites blk) hR]
    exact delete_missing_eq blk _ _ h hS

theorem liftedWeight_admissible {D : Finset V} {r : ℕ}
    (w : Supports V r → ℝ) (hw : QuditWeights.Admissible (fun R : Supports V r => R.val) w) :
    QuditWeights.Admissible (fun R : Supports {v : V // v ∉ D} r => R.val) (fun R => w (liftSupport R)) := by
  constructor
  · intro R
    exact hw.1 _
  · intro v
    unfold QuditWeights.load
    let s := Finset.univ.filter (fun R : Supports {v : V // v ∉ D} r => v ∈ R.val)
    let u := Finset.univ.filter (fun R : Supports V r => v.val ∈ R.val)
    have hs : s.image liftSupport ⊆ u := by
      intro R hR
      obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_liftSet_subtype Q.val v).mpr (Finset.mem_filter.mp hQ).2⟩
    change (∑ R ∈ s, w (liftSupport R)^2) ≤ 1
    calc
      _ = ∑ R ∈ s.image liftSupport, w R^2 := by
        rw [Finset.sum_image (fun x _ y _ h => liftSupport_injective h)]
      _ ≤ ∑ R ∈ u, w R^2 := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 := hw.2 v.val

end
end QuditResidualIntegration
#print axioms QuditResidualIntegration.liftSupport_exists
#print axioms QuditResidualIntegration.surviving_eq_iff_subset
#print axioms QuditResidualIntegration.liftedWeight_admissible
