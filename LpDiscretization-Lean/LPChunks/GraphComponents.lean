import LPChunks.Graphs

open scoped BigOperators

namespace PTGraphs

/-- Vertices are occurrences or already decoded records. An edge joins
two vertices when their supports have a common address. -/
def supportAdjacent {V I : Type*} [DecidableEq I]
    (U : V → Finset I) (a b : V) : Prop :=
  (U a ∩ U b).Nonempty

/-- Connectivity is restricted to the finite set of available vertices. -/
def supportReach {V I : Type*} [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (a b : V) : Prop :=
  Relation.ReflTransGen
    (fun x y => x ∈ S ∧ y ∈ S ∧ supportAdjacent U x y) a b

noncomputable def supportComponent {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (a : V) : Finset V := by
  classical
  exact S.filter (fun b => supportReach S U a b)

theorem support_component_mem {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (a b : V) :
    b ∈ supportComponent S U a ↔ b ∈ S ∧ supportReach S U a b := by
  classical
  simp only [supportComponent, Finset.mem_filter]

theorem support_component_root {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (a : V) (ha : a ∈ S) :
    a ∈ supportComponent S U a :=
  (support_component_mem S U a a).2 ⟨ha, Relation.ReflTransGen.refl⟩

theorem support_component_closed {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (a b c : V)
    (hb : b ∈ supportComponent S U a) (hc : c ∈ S)
    (he : supportAdjacent U b c) :
    c ∈ supportComponent S U a := by
  obtain ⟨hbS, hab⟩ := (support_component_mem S U a b).1 hb
  exact (support_component_mem S U a c).2
    ⟨hc, hab.tail ⟨hbS, hc, he⟩⟩

/-- A shared address forces the other vertex into the component.
This applies also to the bipartite attachment step of the manuscript. -/
theorem support_component_absorbs_overlap {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (a c : V) (hc : c ∈ S)
    (i : I) (hi : i ∈ (supportComponent S U a).biUnion U)
    (hic : i ∈ U c) :
    c ∈ supportComponent S U a := by
  obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hi
  exact support_component_closed S U a b c hb hc
    ⟨i, Finset.mem_inter.mpr ⟨hib, hic⟩⟩

/-- Separate vertex components cannot share an address. -/
theorem support_components_disjoint {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (a b : V)
    (hd : Disjoint (supportComponent S U a) (supportComponent S U b)) :
    Disjoint ((supportComponent S U a).biUnion U)
      ((supportComponent S U b).biUnion U) := by
  rw [Finset.disjoint_left] at hd ⊢
  intro i hi hj
  obtain ⟨c, hc, hic⟩ := Finset.mem_biUnion.mp hj
  have hcS := ((support_component_mem S U b c).1 hc).1
  exact hd (support_component_absorbs_overlap S U a c hcS i hi hic) hc

/-- The union of the component supports costs at most D addresses
per occurrence, including repeated labels. -/
theorem support_component_card_bound {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (a : V) (D : ℕ)
    (hU : ∀ v ∈ S, (U v).card ≤ D) :
    ((supportComponent S U a).biUnion U).card ≤ S.card * D := by
  have hs : supportComponent S U a ⊆ S := by
    intro v hv
    exact ((support_component_mem S U a v).1 hv).1
  exact (neighborhood_union_bound (supportComponent S U a) U D
    (fun v hv => hU v (hs hv))).trans
      (Nat.mul_le_mul_right D (Finset.card_le_card hs))

#print axioms support_component_mem
#print axioms support_component_root
#print axioms support_component_closed
#print axioms support_component_absorbs_overlap
#print axioms support_components_disjoint
#print axioms support_component_card_bound


/-- Reachability in the intersection graph is symmetric. -/
theorem support_reach_symm {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) {a b : V}
    (h : supportReach S U a b) : supportReach S U b a := by
  have hs : Symmetric (fun x y : V =>
      x ∈ S ∧ y ∈ S ∧ supportAdjacent U x y) := by
    intro x y hxy
    obtain ⟨hx,hy,i,hi⟩ := hxy
    have hi' := Finset.mem_inter.mp hi
    exact ⟨hy,hx,i,Finset.mem_inter.mpr ⟨hi'.2,hi'.1⟩⟩
  exact Relation.ReflTransGen.symmetric hs h

/-- Two roots connected by a path describe the same component. -/
theorem support_component_eq_of_reach {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) {a b : V}
    (h : supportReach S U a b) :
    supportComponent S U a = supportComponent S U b := by
  have hr := support_reach_symm S U h
  ext c
  simp only [support_component_mem]
  constructor
  · intro hc
    exact ⟨hc.1,hr.trans hc.2⟩
  · intro hc
    exact ⟨hc.1,h.trans hc.2⟩

/-- Distinct components are disjoint, including components containing
isolated occurrences. -/
theorem support_component_disjoint_of_ne {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (a b : V)
    (hne : supportComponent S U a ≠ supportComponent S U b) :
    Disjoint (supportComponent S U a) (supportComponent S U b) := by
  rw [Finset.disjoint_left]
  intro c hc hd
  have ha := ((support_component_mem S U a c).1 hc).2
  have hb := ((support_component_mem S U b c).1 hd).2
  exact hne (support_component_eq_of_reach S U
    (ha.trans (support_reach_symm S U hb)))

/-- The finite family of actual components, with duplicate roots removed. -/
noncomputable def supportPartition {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) : Finset (Finset V) :=
  S.image (supportComponent S U)

/-- Every vertex occurs in a component, and every component consists
only of available vertices. -/
theorem support_partition_cover {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) :
    (supportPartition S U).biUnion id = S := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨C,hC,hvC⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hC
    exact ((support_component_mem S U a v).1 hvC).1
  · intro hv
    exact Finset.mem_biUnion.mpr
      ⟨supportComponent S U v,Finset.mem_image.mpr ⟨v,hv,rfl⟩,
        support_component_root S U v hv⟩

/-- The actual address unions of distinct components are disjoint.
This constructs the disjointness used by the paired-record energy
estimate, for a single intersection-graph assembly step. -/
theorem support_partition_addresses_disjoint {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I)
    (C D : Finset V) (hC : C ∈ supportPartition S U)
    (hD : D ∈ supportPartition S U) (hne : C ≠ D) :
    Disjoint (C.biUnion U) (D.biUnion U) := by
  classical
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hD
  exact support_components_disjoint S U a b
    (support_component_disjoint_of_ne S U a b hne)

#print axioms support_reach_symm
#print axioms support_component_eq_of_reach
#print axioms support_component_disjoint_of_ne
#print axioms support_partition_cover
#print axioms support_partition_addresses_disjoint


/-- Disjointness on the vertex side of the constructed partition. -/
theorem support_partition_vertices_disjoint {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) :
    Set.PairwiseDisjoint (↑(supportPartition S U) : Set (Finset V)) id := by
  classical
  intro C hC D hD hne
  change C ∈ supportPartition S U at hC
  change D ∈ supportPartition S U at hD
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hD
  exact support_component_disjoint_of_ne S U a b hne

/-- Every occurrence contributes exactly once to a sum over records.
Taking an indicator of a layer gives its profile conservation. -/
theorem support_partition_sum {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (g : V → ℝ) :
    (∑ C ∈ supportPartition S U, ∑ v ∈ C, g v) = ∑ v ∈ S, g v := by
  classical
  calc
    _ = ∑ v ∈ (supportPartition S U).biUnion id, g v :=
      (Finset.sum_biUnion (support_partition_vertices_disjoint S U)).symm
    _ = _ := by rw [support_partition_cover S U]

/-- The scalar output of one merged record, after clipping. -/
noncomputable def clippedRecord {V I : Type*}
    (P : V → I → ℝ) (theta : ℝ) (C : Finset V) (i : I) : ℝ :=
  clip theta (∑ v ∈ C, P v i)

/-- An unclipped record sum is zero outside the union of its
constituent supports. -/
theorem record_sum_zero_outside {V I : Type*}
    [DecidableEq I] (U : V → Finset I) (P : V → I → ℝ)
    (C : Finset V) (i : I) (hi : i ∉ C.biUnion U)
    (hP : ∀ v ∈ C, ∀ j ∉ U v, P v j = 0) :
    (∑ v ∈ C, P v i) = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  apply hP v hv i
  intro hui
  exact hi (Finset.mem_biUnion.mpr ⟨v,hv,hui⟩)

/-- The actual clipped support is a subset of the union of the
constituent supports. Thus clipping cannot create an overlap. -/
theorem clipped_record_zero_outside {V I : Type*}
    [DecidableEq I] (U : V → Finset I) (P : V → I → ℝ)
    (theta : ℝ) (C : Finset V) (i : I) (hi : i ∉ C.biUnion U)
    (hP : ∀ v ∈ C, ∀ j ∉ U v, P v j = 0) :
    clippedRecord P theta C i = 0 := by
  rw [clippedRecord, record_sum_zero_outside U P C i hi hP]
  unfold clip
  split_ifs <;> rfl

/-- One complete merging and clipping step of the localized
approximation construction. Components are constructed from the
available vertices and their supports; disjointness and the
identity with clipping the global sum are conclusions. -/
theorem support_partition_clip_step {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (P : V → I → ℝ)
    (theta : ℝ) (hP : ∀ v ∈ S, ∀ i ∉ U v, P v i = 0) :
    (∀ C ∈ supportPartition S U, ∀ D ∈ supportPartition S U,
      ∀ i, clippedRecord P theta C i ≠ 0 →
        clippedRecord P theta D i ≠ 0 → C = D) ∧
    (∀ i, (∑ C ∈ supportPartition S U, clippedRecord P theta C i) =
      clip theta (∑ v ∈ S, P v i)) := by
  classical
  have hsub (C : Finset V) (hC : C ∈ supportPartition S U) : C ⊆ S := by
    intro v hv
    have hu : v ∈ (supportPartition S U).biUnion id :=
      Finset.mem_biUnion.mpr ⟨C,hC,hv⟩
    rw [support_partition_cover S U] at hu
    exact hu
  have hzero (C : Finset V) (hC : C ∈ supportPartition S U)
      (i : I) (hi : i ∉ C.biUnion U) : (∑ v ∈ C, P v i) = 0 :=
    record_sum_zero_outside U P C i hi
      (fun v hv => hP v (hsub C hC hv))
  have hraw (i : I) :
      ∀ C ∈ supportPartition S U, ∀ D ∈ supportPartition S U,
        C ≠ D → (∑ v ∈ C, P v i) = 0 ∨ (∑ v ∈ D, P v i) = 0 := by
    intro C hC D hD hne
    by_cases hi : i ∈ C.biUnion U
    · exact Or.inr (hzero D hD i (fun hd =>
        (Finset.disjoint_left.mp
          (support_partition_addresses_disjoint S U C D hC hD hne)) hi hd))
    · exact Or.inl (hzero C hC i hi)
  constructor
  · intro C hC D hD i hneC hneD
    by_contra hne
    rcases hraw i C hC D hD hne with h | h
    · apply hneC
      rw [clippedRecord, h]
      unfold clip
      split_ifs <;> rfl
    · apply hneD
      rw [clippedRecord, h]
      unfold clip
      split_ifs <;> rfl
  · intro i
    calc
      _ = clip theta (∑ C ∈ supportPartition S U, ∑ v ∈ C, P v i) := by
        exact (clip_finset_sum_disjoint (supportPartition S U)
          (fun C => ∑ v ∈ C, P v i) theta (hraw i)).symm
      _ = _ := by rw [support_partition_sum S U (fun v => P v i)]

#print axioms support_partition_vertices_disjoint
#print axioms support_partition_sum
#print axioms record_sum_zero_outside
#print axioms clipped_record_zero_outside
#print axioms support_partition_clip_step


/-- A finite family of genuine record functions, deleting empty
records. Nonzero functions cannot coincide when their supports are
disjoint, so passage to the image loses no contributions. -/
theorem clipped_nonzero_family {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (P : V → I → ℝ)
    (theta : ℝ) (hP : ∀ v ∈ S, ∀ i ∉ U v, P v i = 0) :
    ∃ R : Finset (I → ℝ),
      (∀ r ∈ R, ∃ i, r i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i, r i ≠ 0 → s i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r i) = clip theta (∑ v ∈ S, P v i)) := by
  classical
  let A := (supportPartition S U).filter
    (fun C => ∃ i, clippedRecord P theta C i ≠ 0)
  let R := A.image (clippedRecord P theta)
  obtain ⟨hd,hs⟩ := support_partition_clip_step S U P theta hP
  have hinj : ∀ C ∈ A, ∀ D ∈ A,
      clippedRecord P theta C = clippedRecord P theta D → C = D := by
    intro C hC D hD he
    obtain ⟨hc,i,hi⟩ := Finset.mem_filter.mp hC
    have hdi : clippedRecord P theta D i ≠ 0 := by
      rw [← he]
      exact hi
    exact hd C hc D (Finset.mem_filter.mp hD).1 i hi hdi
  refine ⟨R,?_,?_,?_⟩
  · intro r hr
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp hC).2
  · intro r hr s hs' i hir his
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hs'
    have he := hd C (Finset.mem_filter.mp hC).1 D
      (Finset.mem_filter.mp hD).1 i hir his
    rw [he]
  · intro i
    calc
      _ = ∑ C ∈ A, clippedRecord P theta C i :=
        Finset.sum_image (s := A) (g := clippedRecord P theta) (f := fun r : I → ℝ => r i) hinj
      _ = ∑ C ∈ supportPartition S U, clippedRecord P theta C i := by
        change (∑ C ∈ (supportPartition S U).filter (fun C => ∃ j, clippedRecord P theta C j ≠ 0), clippedRecord P theta C i) = _
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro C hC hnot
        by_contra hn
        exact hnot (Finset.mem_filter.mpr ⟨hC, i, hn⟩)
      _ = _ := hs i

/-- Realize an entire clipping recursion by finite families with
disjoint nonempty supports. The layer inputs are finite indexed
lists of scalar functions. Distinct occurrences retain distinct
indices at each merge. This theorem concerns the values of the
records; encoding their provenance and bounding the number of
possible encodings remain separate tasks. -/
theorem layered_clipping_realized {V I : Type*} [DecidableEq V]
    [Fintype I] [DecidableEq I]
    (L : ℕ → Finset V) (P : ℕ → V → I → ℝ) (theta : ℕ → ℝ)
    (n : ℕ) :
    ∃ R : Finset (I → ℝ),
      (∀ r ∈ R, ∃ i, r i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i, r i ≠ 0 → s i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r i) =
        accumulated (fun j k => ∑ v ∈ L j, P j v k) theta n i) := by
  classical
  induction n with
  | zero =>
    refine ⟨∅,?_,?_,?_⟩
    · simp
    · simp
    · intro i
      simp [accumulated]
  | succ n ih =>
    obtain ⟨R,_hnonempty,_hdisjoint,hR⟩ := ih
    let S : Finset (V ⊕ (I → ℝ)) := (L n).disjSum R
    let Q : (V ⊕ (I → ℝ)) → I → ℝ := Sum.elim (P n) id
    let U : (V ⊕ (I → ℝ)) → Finset I :=
      fun a => Finset.univ.filter (fun i => Q a i ≠ 0)
    have hQ : ∀ a ∈ S, ∀ i ∉ U a, Q a i = 0 := by
      intro a _ i hi
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hne⟩)
    obtain ⟨R',hn',hd',hs'⟩ := clipped_nonzero_family S U Q (theta n) hQ
    refine ⟨R',hn',hd',?_⟩
    intro i
    have hsum : (∑ a ∈ S, Q a i) =
        (∑ v ∈ L n, P n v i)+(∑ r ∈ R, r i) := by
      change (∑ a ∈ (L n).disjSum R, Q a i) = _
      rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion]
      rw [Finset.sum_map, Finset.sum_map]
      rfl
    calc
      _ = clip (theta n) (∑ a ∈ S, Q a i) := hs' i
      _ = _ := by simp only [hsum,hR i,accumulated]

#print axioms clipped_nonzero_family
#print axioms layered_clipping_realized

end PTGraphs

