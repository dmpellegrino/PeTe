import FluxLimit
noncomputable section
namespace Helson
open Set Filter Topology MeasureTheory

variable {K : Set ℂ}

def Block (K : Set ℂ) (B : Set ℂ) : Prop :=
  ∃ x ∈ K, B = connectedComponentIn K x

theorem block_compact (hk : IsCompact K) {B : Set ℂ} (hb : Block K B) :
    IsCompact B ∧ IsConnected B ∧ B ⊆ K := by
  obtain ⟨x,hx,rfl⟩ := hb
  letI := isCompact_iff_compactSpace.mp hk
  refine ⟨?_,isConnected_connectedComponentIn_iff.mpr hx,connectedComponentIn_subset _ _⟩
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem block_separate (hk : IsCompact K) {B U : Set ℂ} (hb : Block K B)
    (ho : IsOpen U) (hu : B ⊆ U) :
    ∃ V : Set K, IsClopen V ∧ B ⊆ Subtype.val '' V ∧ Subtype.val '' V ⊆ U := by
  obtain ⟨x,hx,rfl⟩ := hb
  letI := isCompact_iff_compactSpace.mp hk
  let y : K := ⟨x,hx⟩
  rw [connectedComponentIn_eq_image hx] at hu ⊢
  let T := (Subtype.val : K → ℂ) ⁻¹' Uᶜ
  have ht : IsCompact T := (ho.isClosed_compl.preimage continuous_subtype_val).isCompact
  have he : T ∩ connectedComponent y = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    exact fun z hz => hz.1 (hu ⟨z,hz.2,rfl⟩)
  rw [connectedComponent_eq_iInter_isClopen y] at he
  obtain ⟨s,hs⟩ := ht.elim_finite_subfamily_closed _
    (fun i : {s : Set K // IsClopen s ∧ y ∈ s} => i.2.1.1) he
  refine ⟨⋂ i ∈ s, i.val, isClopen_biInter_finset fun i _ => i.2.1,
    image_subset _ (subset_iInter₂ fun i _ => i.2.1.connectedComponent_subset i.2.2), ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact Classical.byContradiction (fun hn => (show (T ∩ ⋂ i ∈ s, i.val).Nonempty from ⟨z,hn,hz⟩).ne_empty hs)

theorem blocks_flux (hk : IsCompact K) (hs : K ⊆ Metric.ball (0:ℂ) 1)
    (good : ∀ B, Block K B → FluxAt B)
    (s : Finset (Set ℂ)) (hb : ∀ B ∈ s, Block K B) : FluxAt (⋃ B ∈ s, B) := by
  apply flux_finite s id (fun B h => (block_compact hk (hb B h)).1)
    (fun B h => (block_compact hk (hb B h)).2.2.trans hs) _ (fun B h => good B (hb B h))
  intro B h C k ne
  obtain ⟨x,_,rfl⟩ := hb B h
  obtain ⟨y,_,rfl⟩ := hb C k
  exact disjoint_left.mpr fun z hz hz' => ne ((connectedComponentIn_eq hz).trans
    (connectedComponentIn_eq hz').symm)

#print axioms block_compact
#print axioms block_separate
#print axioms blocks_flux
end Helson
