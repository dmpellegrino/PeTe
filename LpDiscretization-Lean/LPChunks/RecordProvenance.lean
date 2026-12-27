import LPChunks.GraphComponents

open scoped BigOperators

namespace PTGraphs

/-- Every surviving component inherits the sum of the profiles of
its constituent occurrences or earlier records. -/
def mergedProfile {V J : Type*}
    (nu : V → J → ℕ) (C : Finset V) (j : J) : ℕ :=
  ∑ v ∈ C, nu v j

/-- Discarding entire components never increases any coordinate
of the profile. This also covers zero and empty records. -/
theorem surviving_profile_budget {V I J : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (nu : V → J → ℕ)
    (R : Finset (Finset V)) (hR : R ⊆ supportPartition S U)
    (j : J) :
    (∑ C ∈ R, mergedProfile nu C j) ≤ ∑ v ∈ S, nu v j := by
  classical
  have he : (∑ C ∈ supportPartition S U, mergedProfile nu C j) =
      ∑ v ∈ S, nu v j := by
    have h := support_partition_sum S U (fun v => (nu v j : ℝ))
    unfold mergedProfile
    exact_mod_cast h
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Nat.zero_le _)

/-- In particular the rule that discards empty records, or records
exceeding a prescribed support bound, respects the profile budget. -/
theorem filtered_profile_budget {V I J : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (nu : V → J → ℕ)
    (keep : Finset V → Prop) [DecidablePred keep] (j : J) :
    (∑ C ∈ (supportPartition S U).filter keep, mergedProfile nu C j) ≤
      ∑ v ∈ S, nu v j :=
  surviving_profile_budget S U nu _ (Finset.filter_subset _ _) j

#print axioms surviving_profile_budget
#print axioms filtered_profile_budget

/-- A component containing an occurrence with a nonzero profile
has a nonzero merged profile, by positivity of the natural counts. -/
theorem merged_profile_nonzero {V J : Type*}
    (nu : V → J → ℕ) (C : Finset V) (v : V)
    (hv : v ∈ C) (hn : nu v ≠ 0) : mergedProfile nu C ≠ 0 := by
  classical
  intro hz
  apply hn
  funext j
  have hsum : (∑ w ∈ C, nu w j) = 0 :=
    congrArg (fun p : J → ℕ => p j) hz
  have hle : nu v j ≤ ∑ w ∈ C, nu w j :=
    Finset.single_le_sum (fun w _ => Nat.zero_le (nu w j)) hv
  rw [hsum] at hle
  exact Nat.eq_zero_of_le_zero hle

#print axioms merged_profile_nonzero

/-- A concrete merging step retaining both the clipped function and
its occurrence profile. Empty records are discarded, and distinct
surviving records have disjoint supports. The profile is conserved
up to the discarded components. -/
theorem profiled_clipping_step {V I J : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (P : V → I → ℝ)
    (nu : V → J → ℕ) (theta : ℝ)
    (hP : ∀ v ∈ S, ∀ i ∉ U v, P v i = 0) :
    ∃ R : Finset ((I → ℝ) × (J → ℕ)),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i, r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r.1 i) = clip theta (∑ v ∈ S, P v i)) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤ ∑ v ∈ S, nu v j) ∧
      ((∀ v ∈ S, nu v ≠ 0) → ∀ r ∈ R, r.2 ≠ 0) := by
  classical
  let A := (supportPartition S U).filter
    (fun C => ∃ i, clippedRecord P theta C i ≠ 0)
  let F : Finset V → (I → ℝ) × (J → ℕ) :=
    fun C => (clippedRecord P theta C, mergedProfile nu C)
  let R := A.image F
  obtain ⟨hd,hs⟩ := support_partition_clip_step S U P theta hP
  have hinj : ∀ C ∈ A, ∀ D ∈ A, F C = F D → C = D := by
    intro C hC D hD he
    obtain ⟨hc,i,hi⟩ := Finset.mem_filter.mp hC
    have hf : clippedRecord P theta C i = clippedRecord P theta D i :=
      congrArg (fun r : (I → ℝ) × (J → ℕ) => r.1 i) he
    have hj : clippedRecord P theta D i ≠ 0 := by
      rw [← hf]
      exact hi
    exact hd C hc D (Finset.mem_filter.mp hD).1 i hi hj
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp hC).2
  · intro r hr s hs' i hir his
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hs'
    have he := hd C (Finset.mem_filter.mp hC).1 D
      (Finset.mem_filter.mp hD).1 i hir his
    exact congrArg F he
  · intro i
    calc
      _ = ∑ C ∈ A, clippedRecord P theta C i :=
        Finset.sum_image (s := A) (g := F)
          (f := fun r : (I → ℝ) × (J → ℕ) => r.1 i) hinj
      _ = ∑ C ∈ supportPartition S U, clippedRecord P theta C i := by
        change (∑ C ∈ (supportPartition S U).filter
          (fun C => ∃ j, clippedRecord P theta C j ≠ 0),
          clippedRecord P theta C i) = _
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro C hC hnot
        by_contra hn
        exact hnot (Finset.mem_filter.mpr ⟨hC,i,hn⟩)
      _ = _ := hs i
  · intro j
    calc
      _ = ∑ C ∈ A, mergedProfile nu C j :=
        Finset.sum_image (s := A) (g := F)
          (f := fun r : (I → ℝ) × (J → ℕ) => r.2 j) hinj
      _ ≤ _ := surviving_profile_budget S U nu A (Finset.filter_subset _ _) j
  · intro hnu r hr
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hr
    have hpart : C ∈ S.image (supportComponent S U) :=
      (Finset.mem_filter.mp hC).1
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hpart
    have hvc : v ∈ C := by
      rw [← he]
      exact support_component_root S U v hv
    exact merged_profile_nonzero nu C v hvc (hnu v hv)

#print axioms profiled_clipping_step

/-- Iterate the actual merging procedure while retaining the profile
of every surviving record. Each input occurrence contributes its
profile at most once, even across successive clipping layers. -/
theorem layered_profiled_clipping {V I J : Type*}
    [DecidableEq V] [Fintype I] [DecidableEq I]
    (L : ℕ → Finset V) (P : ℕ → V → I → ℝ)
    (nu : ℕ → V → J → ℕ) (theta : ℕ → ℝ) (n : ℕ) :
    ∃ R : Finset ((I → ℝ) × (J → ℕ)),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i, r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r.1 i) =
        accumulated (fun k i => ∑ v ∈ L k, P k v i) theta n i) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤
        ∑ k ∈ Finset.range n, ∑ v ∈ L k, nu k v j) ∧
      ((∀ k < n, ∀ v ∈ L k, nu k v ≠ 0) → ∀ r ∈ R, r.2 ≠ 0) := by
  classical
  induction n with
  | zero =>
    refine ⟨∅,?_,?_,?_,?_,?_⟩
    · simp
    · simp
    · intro i
      simp [accumulated]
    · simp
    · simp
  | succ n ih =>
    obtain ⟨R,_hn,_hd,hR,hnu,hnz⟩ := ih
    let S : Finset (V ⊕ ((I → ℝ) × (J → ℕ))) := (L n).disjSum R
    let Q : (V ⊕ ((I → ℝ) × (J → ℕ))) → I → ℝ :=
      Sum.elim (P n) Prod.fst
    let N : (V ⊕ ((I → ℝ) × (J → ℕ))) → J → ℕ :=
      Sum.elim (nu n) Prod.snd
    let U := fun a => Finset.univ.filter (fun i => Q a i ≠ 0)
    have hQ : ∀ a ∈ S, ∀ i ∉ U a, Q a i = 0 := by
      intro a _ i hi
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hne⟩)
    obtain ⟨R',hn',hd',hs',hp',hz'⟩ :=
      profiled_clipping_step S U Q N (theta n) hQ
    refine ⟨R',hn',hd',?_,?_,?_⟩
    · intro i
      have hsum : (∑ a ∈ S, Q a i) =
          (∑ v ∈ L n, P n v i)+(∑ r ∈ R, r.1 i) := by
        change (∑ a ∈ (L n).disjSum R, Q a i) = _
        rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion]
        rw [Finset.sum_map, Finset.sum_map]
        rfl
      calc
        _ = clip (theta n) (∑ a ∈ S, Q a i) := hs' i
        _ = _ := by simp only [hsum,hR i,accumulated]
    · intro j
      have hsum : (∑ a ∈ S, N a j) =
          (∑ v ∈ L n, nu n v j)+(∑ r ∈ R, r.2 j) := by
        change (∑ a ∈ (L n).disjSum R, N a j) = _
        rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion]
        rw [Finset.sum_map, Finset.sum_map]
        rfl
      calc
        _ ≤ ∑ a ∈ S, N a j := hp' j
        _ = _ := hsum
        _ ≤ (∑ v ∈ L n, nu n v j) +
            ∑ k ∈ Finset.range n, ∑ v ∈ L k, nu k v j :=
          Nat.add_le_add_left (hnu j) _
        _ = _ := by rw [Finset.sum_range_succ, Nat.add_comm]
    · intro hinput
      apply hz'
      intro a ha
      cases a with
      | inl v =>
        have hv : v ∈ L n := by simpa [S] using ha
        exact hinput n (Nat.lt_succ_self n) v hv
      | inr r =>
        have hr : r ∈ R := by simpa [S] using ha
        exact hnz (fun k hk v hv => hinput k (Nat.lt_trans hk (Nat.lt_succ_self n)) v hv) r hr

#print axioms layered_profiled_clipping

/-- A band map vanishing at zero commutes with a sum of disjoint
records, coordinate by coordinate. No linearity of the band is
needed. This allows the nonlinear height bands to be applied to
the already constructed profiled records. -/
theorem profiled_band_sum {I J : Type*}
    (R : Finset ((I → ℝ) × (J → ℕ))) (f : ℝ → ℝ)
    (hf : f 0 = 0)
    (hd : ∀ r ∈ R, ∀ s ∈ R, ∀ i,
      r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) (i : I) :
    (∑ r ∈ R, f (r.1 i)) = f (∑ r ∈ R, r.1 i) := by
  classical
  by_cases h : ∃ r ∈ R, r.1 i ≠ 0
  · obtain ⟨r,hr,hi⟩ := h
    have hz : ∀ s ∈ R, s ≠ r → s.1 i = 0 := by
      intro s hs hsr
      by_contra hn
      exact hsr (hd s hs r hr i hn hi)
    have hraw : (∑ s ∈ R, s.1 i) = r.1 i := by
      apply Finset.sum_eq_single r
      · exact hz
      · intro hn
        exact (hn hr).elim
    have hband : (∑ s ∈ R, f (s.1 i)) = f (r.1 i) := by
      apply Finset.sum_eq_single r
      · intro s hs hsr
        rw [hz s hs hsr,hf]
      · intro hn
        exact (hn hr).elim
    rw [hraw,hband]
  · have hz : ∀ r ∈ R, r.1 i = 0 := by
      intro r hr
      by_contra hn
      exact h ⟨r,hr,hn⟩
    have hraw : (∑ r ∈ R, r.1 i) = 0 := Finset.sum_eq_zero hz
    have hband : (∑ r ∈ R, f (r.1 i)) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [hz r hr,hf]
    rw [hraw,hband,hf]

/-- Two disjoint profiled families at successive resolutions can be
paired by taking the intersection graph of their transformed
supports. The actual difference of the nonlinear bands is recovered
exactly; the surviving profiles cost no more than both input budgets. -/
theorem profiled_paired_band {I J : Type*} [Fintype I] [DecidableEq I]
    (A B : Finset ((I → ℝ) × (J → ℕ))) (f : ℝ → ℝ)
    (hf : f 0 = 0)
    (hA : ∀ r ∈ A, ∀ s ∈ A, ∀ i,
      r.1 i ≠ 0 → s.1 i ≠ 0 → r = s)
    (hB : ∀ r ∈ B, ∀ s ∈ B, ∀ i,
      r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) :
    ∃ R : Finset ((I → ℝ) × (J → ℕ)),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i,
        r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r.1 i) =
        f (∑ r ∈ A, r.1 i) - f (∑ r ∈ B, r.1 i)) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤
        (∑ r ∈ A, r.2 j) + ∑ r ∈ B, r.2 j) ∧
      ((∀ r ∈ A, r.2 ≠ 0) → (∀ r ∈ B, r.2 ≠ 0) →
        ∀ r ∈ R, r.2 ≠ 0) := by
  classical
  let S := A.disjSum B
  let P : ((I → ℝ) × (J → ℕ)) ⊕ ((I → ℝ) × (J → ℕ)) → I → ℝ :=
    Sum.elim (fun r i => f (r.1 i)) (fun r i => -f (r.1 i))
  let N : ((I → ℝ) × (J → ℕ)) ⊕ ((I → ℝ) × (J → ℕ)) → J → ℕ :=
    Sum.elim Prod.snd Prod.snd
  let U := fun a => Finset.univ.filter (fun i => P a i ≠ 0)
  have hP : ∀ a ∈ S, ∀ i ∉ U a, P a i = 0 := by
    intro a _ i hi
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hn⟩)
  obtain ⟨R,hn,hd,hs,hp,hz⟩ := profiled_clipping_step S U P N 0 hP
  refine ⟨R,hn,hd,?_,?_,?_⟩
  · intro i
    have he : (∑ a ∈ S, P a i) =
        (∑ r ∈ A, f (r.1 i)) + ∑ r ∈ B, -f (r.1 i) := by
      change (∑ a ∈ A.disjSum B, P a i) = _
      rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion]
      rw [Finset.sum_map,Finset.sum_map]
      rfl
    rw [hs i,he,Finset.sum_neg_distrib,
      profiled_band_sum A f hf hA i,profiled_band_sum B f hf hB i]
    simp only [clip,abs_nonneg,if_true,sub_eq_add_neg]
  · intro j
    have he : (∑ a ∈ S, N a j) =
        (∑ r ∈ A, r.2 j)+(∑ r ∈ B, r.2 j) := by
      change (∑ a ∈ A.disjSum B, N a j) = _
      rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion]
      rw [Finset.sum_map,Finset.sum_map]
      rfl
    rw [← he]
    exact hp j
  · intro ha hb
    apply hz
    intro a hmem
    cases a with
    | inl r => exact ha r (by simpa [S] using hmem)
    | inr r => exact hb r (by simpa [S] using hmem)

#print axioms profiled_band_sum
#print axioms profiled_paired_band

/-- Paths starting from a root remain in its actual component.
If intersecting supports give adjacent labels, the same paths
provide the label connectivity needed in the rooted enumeration. -/
theorem component_label_connectivity {V I B : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (lab : V → I × B)
    (N : I → Finset I)
    (hU : ∀ v ∈ S, U v ⊆ N (lab v).1)
    (hSym : ∀ i j, i ∈ N j → j ∈ N i)
    (r : V) (hr : r ∈ S) :
    ∀ b ∈ supportComponent S U r, Relation.ReflTransGen
      (fun x y => x ∈ supportComponent S U r ∧
        y ∈ supportComponent S U r ∧
        (lab y).1 ∈ (N (lab x).1).biUnion N) r b := by
  have haux : ∀ b, supportReach S U r b →
      b ∈ supportComponent S U r ∧ Relation.ReflTransGen
        (fun x y => x ∈ supportComponent S U r ∧
          y ∈ supportComponent S U r ∧
          (lab y).1 ∈ (N (lab x).1).biUnion N) r b := by
    intro b h
    induction h with
    | refl => exact ⟨support_component_root S U r hr, Relation.ReflTransGen.refl⟩
    | tail _ hedge ih =>
      have hb := support_component_closed S U r _ _ ih.1 hedge.2.1 hedge.2.2
      obtain ⟨i,hi⟩ := hedge.2.2
      have hpair := Finset.mem_inter.mp hi
      have hx := hU _ hedge.1 hpair.1
      have hy := hU _ hedge.2.1 hpair.2
      exact ⟨hb,ih.2.tail ⟨ih.1,hb,
        Finset.mem_biUnion.mpr ⟨i,hx,hSym _ _ hy⟩⟩⟩
  intro b hb
  exact (haux b ((support_component_mem S U r b).1 hb).2).2

/-- Every actual one-layer component can be rooted at any address
of its support. In particular the local count can use the same
fixed decoder at all addresses, not a decoder depending on a root. -/
theorem actual_component_rooted_cover {V I B R : Type*}
    [DecidableEq V] [DecidableEq I] [DecidableEq B] [DecidableEq R]
    (S : Finset V) (U : V → Finset I) (lab : V → I × B)
    (N : I → Finset I) (alphabet : Finset B) (K : ℕ)
    (hU : ∀ v ∈ S, U v ⊆ N (lab v).1)
    (hSym : ∀ i j, i ∈ N j → j ∈ N i)
    (hcoef : ∀ v ∈ S, (lab v).2 ∈ alphabet)
    (C : Finset V) (hC : C ∈ supportPartition S U)
    (hK : C.card ≤ K) (i : I) (hi : i ∈ C.biUnion U)
    (decode : List (I × B) → R) (record : R)
    (hdecode : ∀ s : List V, s.toFinset = C → s.length = C.card →
      decode (s.map lab) = record) :
    record ∈ rootedFamily N alphabet K i C.card decode := by
  classical
  obtain ⟨v,hv,hiv⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨r,_hr,he⟩ := Finset.mem_image.mp hC
  have hv' : v ∈ supportComponent S U r := by
    rw [he]
    exact hv
  obtain ⟨hvS,hrv⟩ := (support_component_mem S U r v).1 hv'
  have hCv : C = supportComponent S U v :=
    he.symm.trans (support_component_eq_of_reach S U hrv)
  have hroot : (lab v).1 ∈ N i := hSym _ _ (hU v hvS hiv)
  have hsub : C ⊆ S := by
    intro w hw
    rw [hCv] at hw
    exact ((support_component_mem S U v w).1 hw).1
  have hconn : ∀ b ∈ C, Relation.ReflTransGen
      (fun x y => x ∈ C ∧ y ∈ C ∧
        (lab y).1 ∈ (N (lab x).1).biUnion N) v b := by
    rw [hCv]
    exact component_label_connectivity S U lab N hU hSym v hvS
  exact rooted_family_covers C v hv lab N alphabet i K hK hroot
    (fun w hw => hcoef w (hsub hw)) hconn decode record hdecode

#print axioms component_label_connectivity
#print axioms actual_component_rooted_cover

/-- Global enumeration for one fixed occurrence count. Local
rooted encodings may overlap between addresses; taking their
union, rather than adding multiplicities, can only improve the
bound. -/
theorem rooted_family_global_count {I B R : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq B] [DecidableEq R]
    (N : I → Finset I) (alphabet : Finset B) (K D Q u : ℕ)
    (hN : ∀ i, (N i).card ≤ D) (hQ : alphabet.card ≤ Q)
    (decode : List (I × B) → R) (records : Finset R)
    (hcover : ∀ r ∈ records, ∃ i,
      r ∈ rootedFamily N alphabet K i u decode) :
    records.card ≤ Fintype.card I * ((D*Q)*(K*(D^2*Q))^(u-1)) := by
  exact address_count_global records
    (fun i => rootedFamily N alphabet K i u decode) _
    hcover (fun i => rooted_family_count N alphabet K D Q hN hQ i u decode)

#print axioms rooted_family_global_count

/-- A list with no loss of cardinality on passing to its finite
set enumerates each occurrence exactly once. The values of distinct
occurrences may nevertheless coincide. -/
theorem occurrence_list_sum {V : Type*} [DecidableEq V]
    {A : Type*} [AddCommMonoid A] (g : V → A) (s : List V)
    (hlen : s.length = s.toFinset.card) :
    (s.map g).sum = ∑ v ∈ s.toFinset, g v := by
  have hbound : ∀ t : List V, t.toFinset.card ≤ t.length := by
    intro t
    induction t with
    | nil => simp
    | cons w t ht =>
      have h : (w :: t).toFinset = insert w t.toFinset := by
        ext x
        simp
      rw [h,List.length_cons]
      by_cases hw : w ∈ t.toFinset
      · rw [Finset.insert_eq_of_mem hw]
        omega
      · rw [Finset.card_insert_of_not_mem hw]
        omega
  induction s with
  | nil => simp
  | cons v s ih =>
    have hset : (v :: s).toFinset = insert v s.toFinset := by
      ext w
      simp
    have hcard := hbound s
    have hv : v ∉ s.toFinset := by
      intro hm
      have he : insert v s.toFinset = s.toFinset := Finset.insert_eq_of_mem hm
      rw [hset,he] at hlen
      simp only [List.length_cons] at hlen
      omega
    have hs : s.length = s.toFinset.card := by
      rw [hset,Finset.card_insert_of_not_mem hv] at hlen
      simp only [List.length_cons] at hlen
      omega
    rw [List.map_cons,List.sum_cons,hset,Finset.sum_insert hv,ih hs]

/-- Decode a list of labels by adding the corresponding functions
and clipping their sum. Repetitions in the list are retained:
only the occurrence identifiers, not the labels, must be distinct. -/
noncomputable def decodeClippedLabels {I B : Type*}
    (F : I × B → I → ℝ) (theta : ℝ) (s : List (I × B)) : I → ℝ :=
  fun i => clip theta ((s.map (fun b => F b i)).sum)

theorem decode_clipped_occurrences {V I B : Type*} [DecidableEq V]
    (lab : V → I × B) (F : I × B → I → ℝ)
    (theta : ℝ) (C : Finset V) (s : List V)
    (hset : s.toFinset = C) (hlen : s.length = C.card) :
    decodeClippedLabels F theta (s.map lab) =
      clippedRecord (fun v => F (lab v)) theta C := by
  funext i
  have hs : s.length = s.toFinset.card := hlen.trans (congrArg Finset.card hset).symm
  have he := occurrence_list_sum (fun v => F (lab v) i) s hs
  rw [hset] at he
  change clip theta (((s.map lab).map (fun b => F b i)).sum) =
    clip theta (∑ v ∈ C, F (lab v) i)
  rw [List.map_map]
  exact congrArg (clip theta) he

/-- The actual clipped component belongs to the enumerated family
with a fixed, explicit decoder. No external decoding hypothesis
is necessary for a single layer. -/
theorem actual_clipped_rooted_cover {V I B : Type*}
    [DecidableEq V] [DecidableEq I] [DecidableEq B]
    (S : Finset V) (U : V → Finset I) (lab : V → I × B)
    (N : I → Finset I) (alphabet : Finset B) (K : ℕ)
    (hU : ∀ v ∈ S, U v ⊆ N (lab v).1)
    (hSym : ∀ i j, i ∈ N j → j ∈ N i)
    (hcoef : ∀ v ∈ S, (lab v).2 ∈ alphabet)
    (F : I × B → I → ℝ) (theta : ℝ)
    (C : Finset V) (hC : C ∈ supportPartition S U)
    (hK : C.card ≤ K) (i : I) (hi : i ∈ C.biUnion U) :
    letI : DecidableEq (I → ℝ) := Classical.decEq _
    clippedRecord (fun v => F (lab v)) theta C ∈
      rootedFamily N alphabet K i C.card (decodeClippedLabels F theta) := by
  classical
  exact actual_component_rooted_cover S U lab N alphabet K hU hSym hcoef
    C hC hK i hi (decodeClippedLabels F theta)
    (clippedRecord (fun v => F (lab v)) theta C)
    (fun s hs hl => decode_clipped_occurrences lab F theta C s hs hl)

#print axioms occurrence_list_sum
#print axioms decode_clipped_occurrences
#print axioms actual_clipped_rooted_cover

end PTGraphs

