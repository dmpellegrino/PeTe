import LPChunks.RootedVariableCaps
import LPChunks.PairedColumnStages
import LPChunks.RootedRetainedCaps

open scoped BigOperators

namespace PTHeight
open PTGraphs Finset
variable {M n : ℕ}

/-- At reverse stage k the earlier (shallower) layers have index
at least k in the reverse order. Their neighbourhoods, the moment
term B, and the current degree bound give the address cap. -/
noncomputable def reverseMergeCap (hn : 0 < n) (N D : Fin n → ℕ)
    (B : ℝ) (k : ℕ) : ℕ :=
  D (reverseColumnIndex hn k) + ⌈B⌉₊ +
    ∑ r ∈ (range n).filter (fun r => k ≤ r),
      N (reverseColumnIndex hn r)*D (reverseColumnIndex hn r)

def reverseActive (n k : ℕ) (j : Fin n) : Prop := n ≤ k+j.val

theorem reverse_merge_cap_antitone (hn : 0 < n) (N D : Fin n → ℕ)
    (B : ℝ) (hD : ∀ i j, i.val ≤ j.val → D i ≤ D j) :
    Antitone (reverseMergeCap hn N D B) := by
  classical
  intro a b hab
  have hidx : (reverseColumnIndex hn b).val ≤ (reverseColumnIndex hn a).val := by
    dsimp [reverseColumnIndex]
    omega
  have hsub : (range n).filter (fun r => b ≤ r) ⊆
      (range n).filter (fun r => a ≤ r) := by
    intro r hr
    obtain ⟨hrn,hrb⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hrn,hab.trans hrb⟩
  unfold reverseMergeCap
  exact Nat.add_le_add (Nat.add_le_add (hD _ _ hidx) le_rfl)
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))

theorem column_stage_dictionary_active
    (L : Fin n → ColumnLayer M) (S : Finset (Fin M)) (hn : 0 < n)
    (k : ℕ) (i : Fin M) (r : ProfiledRecord (Fin M) (Fin n))
    (hr : r ∈ columnStageDictionary L S hn k i) :
    ActiveProfile (reverseActive n (k+1)) r.2 := by
  classical
  unfold columnStageDictionary at hr
  split at hr
  · unfold columnRootedDictionary at hr
    obtain ⟨z,_,rfl⟩ := mem_image.mp hr
    intro j hj
    have h : j = reverseColumnIndex hn k := by
      by_contra he
      exact hj (by simp [columnAtom,he])
    rw [h]
    change n ≤ k+1+(n-1-k)
    omega
  · simp at hr

/-- Charge the largest address cap encountered after the layer enters
the reverse recursion. Since the caps decrease, this is its entry cap,
not the cap of the deepest layer. -/
noncomputable def refinedColumnWeight (hn : 0 < n) (u B : ℝ)
    (N D : Fin n → ℕ) (j : Fin n) : ℝ :=
  max (Real.log (max 1 ((D j:ℝ)*(1+2/u^4))))
    (Real.log (2*(1+((∑ t, N t : ℕ):ℝ)*
      ((reverseMergeCap hn N D B (n-1-j.val):ℝ)+1))))

theorem refined_column_dictionary_mass
    (L : Fin n → ColumnLayer M) (S : Finset (Fin M)) (hn : 0 < n)
    (u e B : ℝ) (N D : Fin n → ℕ)
    (hL : ∀ t, (L t).Valid u (D t:ℝ)) (hS : ∀ t, S ⊆ (L t).labels)
    (hD : ∀ i j, i.val ≤ j.val → D i ≤ D j) (i : Fin M) :
    let K := ∑ t, N t
    let theta := fun k : ℕ => (2:ℝ)^k*e
    let W := refinedColumnWeight hn u B N D
    ∑ r ∈ variableRootedDictionary (columnStageDictionary L S hn)
      theta K (reverseMergeCap hn N D B) (reverseActive n) n i,
      Real.exp (-layerCost (rootedLayerWeight W n) r.2) ≤ 1 := by
  classical
  intro K theta W
  have h0 : ∀ j, 0 ≤ W j := by
    intro j
    apply le_trans _ (le_max_right _ _)
    apply Real.log_nonneg
    have h : 0 ≤ (K:ℝ)*((reverseMergeCap hn N D B (n-1-j.val):ℝ)+1) := by positivity
    linarith
  have hA : ∀ t, (D t:ℝ)*(1+2/u^4) ≤ Real.exp (W t) := by
    intro t
    refine (le_max_right (1:ℝ) ((D t:ℝ)*(1+2/u^4))).trans ?_
    have hp : 0 < max 1 ((D t:ℝ)*(1+2/u^4)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  have hW : ∀ k j, reverseActive n (k+1) j →
      Real.log (2*(1+(K:ℝ)*((reverseMergeCap hn N D B k:ℝ)+1))) ≤ W j := by
    intro k j hj
    have hstart : n-1-j.val ≤ k := by
      unfold reverseActive at hj
      omega
    have hcap := reverse_merge_cap_antitone hn N D B hD hstart
    have hc : (reverseMergeCap hn N D B k:ℝ) ≤
        (reverseMergeCap hn N D B (n-1-j.val):ℝ) := by exact_mod_cast hcap
    refine (Real.log_le_log (by positivity) ?_).trans (le_max_right _ _)
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hc 1) (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
    exact mul_le_mul_of_nonneg_left (add_le_add_left hh 1) (by norm_num)
  exact variable_dictionary_mass (columnStageDictionary L S hn) theta K
    (reverseMergeCap hn N D B) (reverseActive n) W h0
    (fun k j hj => by unfold reverseActive at *; omega) hW
    (column_stage_dictionary_mass L S hn u (fun j => (D j:ℝ)) W hL hS hA)
    (fun k i r hr => ⟨column_stage_dictionary_nonzero L S hn k i r hr,
      column_stage_dictionary_active L S hn k i r hr⟩) n i

/-- Actual lists produce records in the refined universal dictionary.
The previous-stage support bound follows from the moment estimate,
the uniform list error, and the unprocessed layer neighbourhoods. -/
theorem refined_records_from_columns
    (L : Fin n → ColumnLayer M) (c : Fin n → ColumnList M)
    (S : Finset (Fin M)) (z : Fin M → ℝ)
    (u h p B : ℝ) (N D : Fin n → ℕ) (hn : 0 < n)
    (hh : 0 < h) (hp : 0 < p)
    (hL : ∀ t, (L t).Valid u (D t:ℝ)) (hS : ∀ t, S ⊆ (L t).labels)
    (hc : ∀ t, (c t).Valid (L t) (N t:ℝ))
    (hm : (∑ i, |if i ∈ S then z i else 0|^p) ≤ B)
    (he : ∀ i ∈ S, |z i-∑ t : Fin n, (c t).eval (L t) i| ≤ (h/2^(n+1))/2) :
    let e := h/2^(n+1)
    let C := B / ((e/2)^p)
    let K := ∑ t, N t
    let theta := fun k : ℕ => (2:ℝ)^k*e
    ∃ R : Finset (ProfiledRecord (Fin M) (Fin n)),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i, r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, |(∑ r ∈ R, r.1 i)-(if i ∈ S then z i else 0)| < h) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤ N j) ∧
      (∀ r ∈ R, r.2 ≠ 0) ∧
      (∀ r ∈ R, ∀ i, r.1 i ≠ 0 → r ∈ variableRootedDictionary
        (columnStageDictionary L S hn) theta K (reverseMergeCap hn N D C) (reverseActive n) n i) ∧
      (∃ T : Finset (Fin M), T.card ≤ ⌈C⌉₊ ∧
        ∀ r ∈ R, ∀ i ∉ T, r.1 i = 0) := by
  classical
  intro e C K theta
  let V := Σ t : Fin n, Fin (c t).n
  let idx := reverseColumnIndex hn
  let emb (t : Fin n) : Fin (c t).n ↪ V := ⟨fun v => ⟨t,v⟩,by
    intro x y hxy
    exact @sigma_mk_injective (Fin n) (fun k => Fin (c k).n) t x y hxy⟩
  let A := fun k => univ.map (emb (idx k))
  let lab := fun (_ : ℕ) (v : V) =>
    columnAtom (L v.1) S v.1 ((c v.1).anchor v.2) ((c v.1).coeff v.2)
  let G := fun k i => ∑ v ∈ A k, (lab k v).1 i
  let z' := fun i => if i ∈ S then z i else 0
  have he0 : 0 < e := by dsimp [e]; positivity
  have hcount (k : ℕ) (j : Fin n) :
      (∑ v ∈ A k, (lab k v).2 j) = if j = idx k then (c j).n else 0 := by
    unfold A
    rw [sum_map]
    by_cases hj : j = idx k <;> simp [lab,emb,columnAtom,hj]
  have hprof (j : Fin n) : (∑ k ∈ range n, ∑ v ∈ A k, (lab k v).2 j) = (c j).n := by
    simp_rw [hcount]
    have hr (k : ℕ) : j = idx k ↔ j.val = n-1-k := by
      constructor
      · intro heq
        exact congrArg Fin.val heq
      · intro heq
        exact Fin.ext heq
    simp_rw [hr]
    rw [sum_range_reflect (fun k => if j.val = k then (c j).n else 0)]
    simp [eq_comm,j.isLt]
  have hcn (j : Fin n) : (c j).n ≤ N j := by exact_mod_cast (hc j).2.1
  have hb : (∑ j, ∑ k ∈ range n, ∑ v ∈ A k, (lab k v).2 j) ≤ K := by
    simp_rw [hprof]
    exact sum_le_sum (fun j _ => hcn j)
  have hg (k i) : G k i = if i ∈ S then (c (idx k)).eval (L (idx k)) i else 0 := by
    unfold G A
    rw [sum_map]
    by_cases hi : i ∈ S
    · simp only [lab,emb,columnAtom,if_pos hi]; rfl
    · simp [lab,emb,columnAtom,hi]
  have herr (i : Fin M) : |z' i - ∑ k ∈ range n, G k i| ≤ e/2 := by
    simp_rw [hg]
    by_cases hi : i ∈ S
    · simp only [z',if_pos hi]
      let f : ℕ → ℝ := fun k => if hk : k < n then (c ⟨k,hk⟩).eval (L ⟨k,hk⟩) i else 0
      have hs : (∑ k ∈ range n, (c (idx k)).eval (L (idx k)) i) =
          ∑ k ∈ range n, f (n-1-k) := by
        apply sum_congr rfl
        intro k hk
        have hlt : n-1-k < n := by omega
        simp [f,idx,reverseColumnIndex,hlt]
      rw [hs,sum_range_reflect]
      have hf : (∑ k ∈ range n, f k) = ∑ t : Fin n, (c t).eval (L t) i := by
        rw [← Fin.sum_univ_eq_sum_range f]
        apply sum_congr rfl
        intro t _
        simp [f,t.isLt]
      rw [hf]
      exact he i hi
    · simp only [z',if_neg hi,sum_const_zero,sub_zero,abs_zero]
      positivity
  have hinput : ∀ k < n, ∀ v ∈ A k,
      (lab k v).2 ≠ 0 ∧ ActiveProfile (reverseActive n (k+1)) (lab k v).2 := by
    intro k hk v hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    refine ⟨column_atom_profile_nonzero _ _ _ _ _,?_⟩
    intro j hj
    have h : j = idx k := by
      by_contra h
      exact hj (by simp [lab,emb,columnAtom,h])
    rw [h]
    unfold reverseActive
    dsimp [idx,reverseColumnIndex]
    omega
  have hnew : ∀ k < n, ∀ v ∈ A k, (mergeSupport (Sum.inl (lab k v))).card ≤
      reverseMergeCap hn N D C k := by
    intro k hk v hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    have hsub : mergeSupport (Sum.inl (lab k (emb (idx k) w))) ⊆
        (L (idx k)).near ((c (idx k)).anchor w) := by
      intro i hi
      have hne : (lab k (emb (idx k) w)).1 i ≠ 0 := (mem_filter.mp hi).2
      by_contra hout
      by_cases hiS : i ∈ S
      · have hz := (hL (idx k)).2.2.2 _ ((hc (idx k)).1 w) i (hS _ hiS) hout
        exact hne (by simp [lab,emb,columnAtom,hiS,hz])
      · exact hne (by simp [lab,emb,columnAtom,hiS])
    have hdeg : ((L (idx k)).near ((c (idx k)).anchor w)).card ≤ D (idx k) := by
      exact_mod_cast ((hL (idx k)).2.1 _ ((hc (idx k)).1 w)).2.2
    refine (card_le_card hsub).trans (hdeg.trans ?_)
    change D (reverseColumnIndex hn k) ≤ reverseMergeCap hn N D C k
    unfold reverseMergeCap
    omega
  let U := fun r => columnEnvelope (L (idx r)) (c (idx r))
  have hcap (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
      ((accumulatedSupport G theta k).card:ℝ) ≤
      C + ∑ r ∈ (range n).filter (fun r => k ≤ r), (N (idx r):ℝ)*(D (idx r):ℝ) := by
    let A' := (range n).filter (fun r => k ≤ r)
    have hU : ∀ i ∉ A'.biUnion U, ∀ r, (k-1)+1 ≤ r → r < n → G r i = 0 := by
      intro i hi r hr hrn
      have hrA : r ∈ A' := mem_filter.mpr ⟨mem_range.mpr hrn,by omega⟩
      have hu : i ∉ U r := fun h => hi (mem_biUnion.mpr ⟨r,hrA,h⟩)
      rw [hg]
      by_cases hiS : i ∈ S
      · rw [if_pos hiS]
        exact column_eval_zero_outside_envelope _ _ u (D (idx r):ℝ) (N (idx r):ℝ)
          (hL _) (hc _) i (hS _ hiS) hu
      · simp [hiS]
    have hs : ∀ i ∈ accumulatedSupport G theta k,
        accumulated G (fun r => (2:ℝ)^r*e) ((k-1)+1) i ≠ 0 := by
      intro i hi
      have h : (k-1)+1 = k := by omega
      rw [h]
      exact (mem_filter.mp hi).2
    exact retained_support_degree_bound G z' n (k-1) (by omega) p e B hp he0
      (accumulatedSupport G theta k) A' U (N ∘ idx) (D ∘ idx) hm herr hU hs
      (fun r _ => column_envelope_card _ _ u _ _ (hL _) (hc _))
  have hold : ∀ k < n, (accumulatedSupport G theta k).card ≤ reverseMergeCap hn N D C k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst k
      simp [accumulatedSupport,accumulated]
    · have h := hcap k (Nat.pos_of_ne_zero hk0) hk.le
      have hceil : C ≤ (⌈C⌉₊:ℝ) := Nat.le_ceil C
      have hreal : ((accumulatedSupport G theta k).card:ℝ) ≤ (reverseMergeCap hn N D C k:ℝ) := by
        calc
          _ ≤ C + ∑ r ∈ (range n).filter (fun r => k ≤ r), (N (idx r):ℝ)*(D (idx r):ℝ) := h
          _ ≤ (⌈C⌉₊:ℝ) + ∑ r ∈ (range n).filter (fun r => k ≤ r),
              (N (idx r):ℝ)*(D (idx r):ℝ) := add_le_add_right hceil _
          _ ≤ (reverseMergeCap hn N D C k:ℝ) := by
            unfold reverseMergeCap
            push_cast
            dsimp [idx]
            nlinarith only [show 0 ≤ (D (reverseColumnIndex hn k):ℝ) by positivity]
      exact_mod_cast hreal
  have hcover : ∀ k < n, ∀ v ∈ A k, ∀ i, (lab k v).1 i ≠ 0 →
      lab k v ∈ columnStageDictionary L S hn k i := by
    intro k _ v hv i hi
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    have hiS : i ∈ S := by
      apply Classical.byContradiction
      intro hnot
      exact hi (by simp [lab,emb,columnAtom,hnot])
    unfold columnStageDictionary
    simp only [if_pos hiS]
    exact column_atom_rooted_mem _ _ _ u (D (idx k):ℝ) (hL _) (hS _)
      _ ((hc _).1 w) _ ((hc _).2.2 w) i hi
  obtain ⟨R,hnR,hdR,hsR,hpR,hnoR,hrootR⟩ :=
    actual_variable_clipping A lab (columnStageDictionary L S hn) theta K
      (reverseMergeCap hn N D C) (reverseActive n) n
      (fun k j hj => by unfold reverseActive at *; omega) hinput hnew hold hcover hb
  refine ⟨R,hnR,hdR,?_,?_,fun r hr => (hnoR r hr).1,hrootR,?_⟩
  · intro i
    rw [hsR i]
    exact final_clipping_error G n h hh _ herr i
  · intro j
    exact (hpR j).trans ((hprof j).le.trans (hcn j))
  · let T := accumulatedSupport G theta n
    have hT : (T.card:ℝ) ≤ C := by
      have h := hcap n hn le_rfl
      have hempty : (range n).filter (fun r => n ≤ r) = ∅ := by
        ext r
        constructor
        · intro hr
          have hl := mem_range.mp (mem_filter.mp hr).1
          have hg := (mem_filter.mp hr).2
          omega
        · intro hr
          simp at hr
      simpa [T,hempty] using h
    refine ⟨T,by exact_mod_cast (hT.trans (Nat.le_ceil C)),?_⟩
    intro r hr i hi
    apply Classical.byContradiction
    intro hrne
    have hs : (∑ s ∈ R, s.1 i) = r.1 i := by
      apply sum_eq_single_of_mem r hr
      intro s hs hsr
      apply Classical.byContradiction
      intro hsi
      exact hsr (hdR s hs r hr i hsi hrne)
    exact hi (mem_filter.mpr ⟨mem_univ _,by rw [← hsR i,hs]; exact hrne⟩)

#print axioms reverse_merge_cap_antitone
#print axioms column_stage_dictionary_active
#print axioms refined_column_dictionary_mass
#print axioms refined_records_from_columns

end PTHeight

