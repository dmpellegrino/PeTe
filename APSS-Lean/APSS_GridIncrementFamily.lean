import APSS_GridFiniteFamily

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Positive increments are completely determined by the later truncation. -/
theorem gridDelta_eq_of_truncation_eq {d : ℕ} (w u : Fin d → ℝ) {r : ℕ}
    (hr : r < d) (hw : 0 < gridDelta w r) (hu : 0 < gridDelta u r)
    (he : gridTruncation w (r+1) = gridTruncation u (r+1)) :
    gridDelta w r = gridDelta u r := by
  obtain ⟨hwmin,i,hi,hie⟩ := gridTruncation_delta_minimum w hr hw
  obtain ⟨humin,j,hj,hje⟩ := gridTruncation_delta_minimum u hr hu
  apply le_antisymm
  · have H := hwmin j (by rwa [he])
    rw [he,hje] at H
    exact H
  · have H := humin i (by rwa [←he])
    rw [←he,hie] at H
    exact H

theorem gridPrevious_eq_of_truncation_eq {d : ℕ} (w u : Fin d → ℝ) {r : ℕ}
    (hr : r < d) (hw : 0 < gridDelta w r) (hu : 0 < gridDelta u r)
    (he : gridTruncation w (r+1) = gridTruncation u (r+1)) :
    gridTruncation w r = gridTruncation u r := by
  funext i
  rw [gridTruncation_recover w r hw,gridTruncation_recover u r hu,
    he,gridDelta_eq_of_truncation_eq w u hr hw hu he]

/-- All information used by an increment ratio is encoded in this triple. -/
def gridIncrementData {d : ℕ} (w : Fin d → ℝ) (r : ℕ) :
    ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
  (gridDelta w r,gridTruncation w r,gridTruncation w (r+1))

theorem gridIncrementData_eq_of_truncation_eq {d : ℕ} (w u : Fin d → ℝ) {r : ℕ}
    (hr : r < d) (hw : 0 < gridDelta w r) (hu : 0 < gridDelta u r)
    (he : gridTruncation w (r+1) = gridTruncation u (r+1)) :
    gridIncrementData w r = gridIncrementData u r := by
  unfold gridIncrementData
  rw [gridDelta_eq_of_truncation_eq w u hr hw hu he,
    gridPrevious_eq_of_truncation_eq w u hr hw hu he,he]

/-- The finite coordinate grid in the unit cube, before imposing the lp bound. -/
def gridCube (N d : ℕ) : Finset (Fin d → ℝ) := by
  classical
  exact Finset.univ.image (fun c : Fin d → Fin (4*N+1) => fun i => gridValue N (c i))

theorem gridCube_mem {N d : ℕ} (hN : 0 < N) (w : Fin d → ℝ)
    (hw : ∀ i, gridLattice N (w i)) (hb : ∀ i, |w i| ≤ 1) :
    w ∈ gridCube N d := by
  classical
  choose a ha using fun i => gridValue_exists hN (hw i) (hb i)
  unfold gridCube
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,funext ha⟩

/-- Actual distinct triples, not a count of all original input vectors. -/
def gridIncrementFamily (N d r : ℕ) : Finset (ℝ × (Fin d → ℝ) × (Fin d → ℝ)) := by
  classical
  exact ((gridCube N d).filter (fun w => 0 < gridDelta w r)).image (fun w => gridIncrementData w r)

theorem gridIncrementFamily_mem {N d : ℕ} (hN : 0 < N) (w : Fin d → ℝ)
    (hw : ∀ i, gridLattice N (w i)) (hb : ∀ i, |w i| ≤ 1) {r : ℕ}
    (hδ : 0 < gridDelta w r) :
    gridIncrementData w r ∈ gridIncrementFamily N d r := by
  classical
  exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨gridCube_mem hN w hw hb,hδ⟩,rfl⟩

theorem gridValue_lattice {N : ℕ} (hN : 0 < N) (a : Fin (4*N+1)) :
    gridLattice N (gridValue N a) := by
  refine ⟨(a.val:ℤ)-2*(N:ℤ),?_⟩
  have H : (2*(N:ℝ)) ≠ 0 := by positivity
  unfold gridValue
  push_cast
  field_simp

theorem gridValue_abs_le_one {N : ℕ} (hN : 0 < N) (a : Fin (4*N+1)) :
    |gridValue N a| ≤ 1 := by
  have hp : 0 < 2*(N:ℝ) := by positivity
  have ha : (a.val:ℝ) ≤ 4*(N:ℝ) := by
    exact_mod_cast (show a.val ≤ 4*N by omega)
  have h0 : 0 ≤ (a.val:ℝ) := by positivity
  rw [abs_le,gridValue]
  constructor
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_le_iff₀ hp]
    linarith

theorem gridIncrementFamily_card {N d r : ℕ} (hN : 0 < N) (hr : r < d) :
    (gridIncrementFamily N d r).card ≤ (d*(4*N+1))^(r+1) := by
  classical
  let F := gridIncrementFamily N d r
  let proj : ℝ × (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) := fun a => a.2.2
  have hproj : Set.InjOn proj (↑F : Set (ℝ × (Fin d → ℝ) × (Fin d → ℝ))) := by
    intro a ha b hb he
    have ha' : a ∈ gridIncrementFamily N d r := ha
    have hb' : b ∈ gridIncrementFamily N d r := hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hb'
    exact gridIncrementData_eq_of_truncation_eq w u hr
      (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hu).2 he
  have hsub : F.image proj ⊆ gridSparseFamily N d (r+1) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    have ha' : a ∈ gridIncrementFamily N d r := ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨hwc,hδ⟩ := Finset.mem_filter.mp hw
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hwc
    exact gridSparseFamily_mem_truncation hN _ (fun i => gridValue_lattice hN (c i))
      (fun i => gridValue_abs_le_one hN (c i)) hr hδ
  calc
    F.card = (F.image proj).card := (Finset.card_image_of_injOn hproj).symm
    _ ≤ (gridSparseFamily N d (r+1)).card := Finset.card_le_card hsub
    _ ≤ _ := gridSparseFamily_card N d (r+1)

#print axioms gridDelta_eq_of_truncation_eq
#print axioms gridPrevious_eq_of_truncation_eq
#print axioms gridIncrementData_eq_of_truncation_eq
#print axioms gridCube_mem
#print axioms gridIncrementFamily_mem
#print axioms gridValue_lattice
#print axioms gridValue_abs_le_one
#print axioms gridIncrementFamily_card
end
end APSS
