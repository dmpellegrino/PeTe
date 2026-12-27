import Mathlib

open scoped BigOperators

namespace PTGraphs

/-- Scalar clipping used in the proof of Localized approximations on
successive graphs. Layers are numbered from deepest to shallowest. -/
noncomputable def clip (t x : ℝ) : ℝ := if t ≤ |x| then x else 0

theorem clip_error (t x : ℝ) (ht : 0 ≤ t) :
    |clip t x - x| ≤ t := by
  unfold clip
  split_ifs with h
  · simpa using ht
  · simpa [abs_neg] using (le_of_lt (lt_of_not_ge h))

#print axioms clip_error

noncomputable def accumulated {ι : Type*} (F : ℕ → ι → ℝ) (theta : ℕ → ℝ) :
    ℕ → ι → ℝ
  | 0 => fun _ => 0
  | n+1 => fun i => clip (theta n) (F n i + accumulated F theta n i)

/-- Accumulated error of the actual clipping recursion, not an
assumption about the approximation produced by it. -/
theorem accumulated_error {ι : Type*} (F : ℕ → ι → ℝ)
    (theta : ℕ → ℝ) (ht : ∀ n, 0 ≤ theta n) (n : ℕ) (i : ι) :
    |accumulated F theta n i - ∑ r ∈ Finset.range n, F r i| ≤
      ∑ r ∈ Finset.range n, theta r := by
  induction n with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change |clip (theta n) (F n i + accumulated F theta n i) -
      ((∑ r ∈ Finset.range n, F r i) + F n i)| ≤ _
    have he : clip (theta n) (F n i + accumulated F theta n i) -
        ((∑ r ∈ Finset.range n, F r i) + F n i) =
        (clip (theta n) (F n i + accumulated F theta n i) -
          (F n i + accumulated F theta n i)) +
        (accumulated F theta n i - ∑ r ∈ Finset.range n, F r i) := by ring
    rw [he]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ theta n + ∑ r ∈ Finset.range n, theta r :=
        add_le_add (clip_error _ _ (ht n)) ih
      _ = _ := add_comm _ _

#print axioms accumulated_error

/-- Thresholds double at each step; the entire previous clipping
loss is exactly one initial threshold less than the current one. -/
theorem doubling_threshold_sum (e : ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range n, (2:ℝ)^r * e) = (2:ℝ)^n * e - e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

#print axioms doubling_threshold_sum

/-- At a nonzero retained coordinate, if the unprocessed layers
vanish there, the original test has modulus at least e/2.
The list approximation is expressed at this coordinate. -/
theorem retained_coordinate_lower {ι : Type*} (F : ℕ → ι → ℝ)
    (e z : ℝ) (he : 0 < e) (n : ℕ) (i : ι)
    (hlist : |z - ((∑ r ∈ Finset.range n, F r i) + F n i)| ≤ e/2)
    (hret : accumulated F (fun r => (2:ℝ)^r*e) (n+1) i ≠ 0) :
    e/2 ≤ |z| := by
  let theta := fun r : ℕ => (2:ℝ)^r*e
  have ht : ∀ r, 0 ≤ theta r := fun r => by dsimp [theta]; positivity
  have herror := accumulated_error F theta ht n i
  change |accumulated F theta n i - ∑ r ∈ Finset.range n, F r i| ≤
    ∑ r ∈ Finset.range n, (2:ℝ)^r*e at herror
  rw [doubling_threshold_sum] at herror
  change clip ((2:ℝ)^n*e) (F n i + accumulated F theta n i) ≠ 0 at hret
  have hthreshold : (2:ℝ)^n*e ≤ |F n i + accumulated F theta n i| := by
    by_contra h
    exact hret (by simp [clip, h])
  have hdecomp : F n i + accumulated F theta n i =
      (accumulated F theta n i - ∑ r ∈ Finset.range n, F r i) +
      (- (z - ((∑ r ∈ Finset.range n, F r i) + F n i)) + z) := by ring
  rw [hdecomp] at hthreshold
  have h1 := abs_add_le
    (accumulated F theta n i - ∑ r ∈ Finset.range n, F r i)
    (- (z - ((∑ r ∈ Finset.range n, F r i) + F n i)) + z)
  have h2 := abs_add_le (- (z - ((∑ r ∈ Finset.range n, F r i) + F n i))) z
  rw [abs_neg] at h2
  linarith

#print axioms retained_coordinate_lower

/-- A weighted counting bound for the retained support outside
earlier neighborhoods. Taking weights |z_i|^p and c=(e/2)^p gives
the first term of the support bound in the manuscript. -/
theorem retained_support_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S U : Finset ι) (w : ι → ℝ) (c W : ℝ) (hc : 0 < c)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i : ι, w i) ≤ W)
    (hlarge : ∀ i ∈ S, i ∉ U → c ≤ w i) :
    (S.card : ℝ) ≤ W/c + (U.card : ℝ) := by
  have hs : ((S \ U).card : ℝ)*c ≤ W := by
    calc
      _ = ∑ _i ∈ S \ U, c := by simp
      _ ≤ ∑ i ∈ S \ U, w i := by
        apply Finset.sum_le_sum
        intro i hi
        exact hlarge i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
      _ ≤ ∑ i : ι, w i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)
      _ ≤ W := hW
  have hs' : ((S \ U).card : ℝ) ≤ W/c := (le_div_iff₀ hc).2 hs
  have hcard : S.card ≤ (S \ U).card + U.card := by
    calc
      _ ≤ ((S \ U) ∪ U).card := Finset.card_le_card (by
        intro i hi
        by_cases h : i ∈ U
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩))
      _ ≤ _ := Finset.card_union_le _ _
  have hcard' : (S.card : ℝ) ≤ ((S \ U).card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast hcard
  linarith

#print axioms retained_support_count


/-- Bound on the union of neighborhoods of occurrences, allowing
repeated labels. The union is bounded by the sum of the cardinalities. -/
theorem neighborhood_union_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (N : α → Finset β) (D : ℕ)
    (hN : ∀ a ∈ S, (N a).card ≤ D) :
    (S.biUnion N).card ≤ S.card * D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_not_mem ha, Nat.add_mul]
    have h1 : (N a).card ≤ D := hN a (Finset.mem_insert_self _ _)
    have h2 : (S.biUnion N).card ≤ S.card * D :=
      ih (fun b hb => hN b (Finset.mem_insert_of_mem hb))
    calc
      _ ≤ (N a).card + (S.biUnion N).card := Finset.card_union_le _ _
      _ ≤ D + S.card * D := Nat.add_le_add h1 h2
      _ = _ := by omega

#print axioms neighborhood_union_bound

/-- The actual recursion approximates a test uniformly within h when
the initial threshold is h / 2^(m+1), as in the manuscript. -/
theorem final_clipping_error {ι : Type*} (F : ℕ → ι → ℝ)
    (m : ℕ) (h : ℝ) (hh : 0 < h) (z : ι → ℝ)
    (hlist : ∀ i, |z i - ∑ r ∈ Finset.range m, F r i| ≤
      (h / (2:ℝ)^(m+1))/2) :
    ∀ i, |accumulated F (fun r => (2:ℝ)^r*(h/(2:ℝ)^(m+1))) m i - z i| < h := by
  intro i
  let e := h/(2:ℝ)^(m+1)
  have he : 0 < e := by dsimp [e]; positivity
  let theta := fun r : ℕ => (2:ℝ)^r*e
  have ht : ∀ r, 0 ≤ theta r := fun r => by dsimp [theta]; positivity
  have herr := accumulated_error F theta ht m i
  change |accumulated F theta m i - ∑ r ∈ Finset.range m, F r i| ≤
    ∑ r ∈ Finset.range m, (2:ℝ)^r*e at herr
  rw [doubling_threshold_sum] at herr
  have hscale : (2:ℝ)^m*e = h/2 := by
    dsimp [e]
    rw [pow_succ]
    have hn : (2:ℝ)^m ≠ 0 := by positivity
    field_simp
    ring
  have hlist' : |z i - ∑ r ∈ Finset.range m, F r i| ≤ e/2 := hlist i
  have hrev : |(∑ r ∈ Finset.range m, F r i) - z i| ≤ e/2 := by
    rw [abs_sub_comm]
    exact hlist'
  change |accumulated F theta m i - z i| < h
  have heq : accumulated F theta m i - z i =
      (accumulated F theta m i - ∑ r ∈ Finset.range m, F r i) +
      ((∑ r ∈ Finset.range m, F r i) - z i) := by ring
  rw [heq]
  have habs := abs_add_le
    (accumulated F theta m i - ∑ r ∈ Finset.range m, F r i)
    ((∑ r ∈ Finset.range m, F r i) - z i)
  linarith

#print axioms final_clipping_error

/-- The retained-support estimate with the actual p-moment weights.
The support lower bound and the earlier-neighborhood count are
separated so they can be composed with the graph records. -/
theorem retained_support_pmoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S U : Finset ι) (z : ι → ℝ) (p e W : ℝ)
    (hp : 0 < p) (he : 0 < e)
    (hW : (∑ i : ι, |z i| ^ p) ≤ W)
    (hlarge : ∀ i ∈ S, i ∉ U → e/2 ≤ |z i|) :
    (S.card : ℝ) ≤ W / ((e/2)^p) + (U.card : ℝ) := by
  apply retained_support_count S U (fun i => |z i| ^ p) ((e/2)^p) W
  · exact Real.rpow_pos_of_pos (by positivity) _
  · intro i
    exact Real.rpow_nonneg (abs_nonneg _) _
  · exact hW
  · intro i hi hu
    exact Real.rpow_le_rpow (by positivity) (hlarge i hi hu) hp.le

#print axioms retained_support_pmoment

/-- If two records have disjoint supports, clipping their sum is
exactly the sum of their clippings. -/
theorem clip_add_disjoint (t x y : ℝ) (h : x = 0 ∨ y = 0) :
    clip t (x+y) = clip t x + clip t y := by
  have hz : clip t 0 = 0 := by unfold clip; split_ifs <;> rfl
  rcases h with hx | hy
  · simp [hx, hz]
  · simp [hy, hz]

#print axioms clip_add_disjoint


/-- Union estimate allowing a different size bound for each layer. -/
theorem layer_union_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (U : α → Finset β) (B : α → ℕ)
    (hU : ∀ r ∈ S, (U r).card ≤ B r) :
    (S.biUnion U).card ≤ ∑ r ∈ S, B r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hU a (Finset.mem_insert_self _ _))
        (ih (fun r hr => hU r (Finset.mem_insert_of_mem hr))))

#print axioms layer_union_card

/-- The support estimate of the manuscript, directly from the full
list approximation and vanishing of unprocessed layers outside U.
The stage index n is zero-based, deepest layer first. -/
theorem retained_support_of_lists {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℕ → ι → ℝ) (z : ι → ℝ) (m n : ℕ) (hn : n+1 ≤ m)
    (p e W : ℝ) (hp : 0 < p) (he : 0 < e) (S U : Finset ι)
    (hW : (∑ i : ι, |z i| ^ p) ≤ W)
    (hlist : ∀ i, |z i - ∑ r ∈ Finset.range m, F r i| ≤ e/2)
    (hU : ∀ i ∉ U, ∀ r, n+1 ≤ r → r < m → F r i = 0)
    (hS : ∀ i ∈ S, accumulated F (fun r => (2:ℝ)^r*e) (n+1) i ≠ 0) :
    (S.card : ℝ) ≤ W / ((e/2)^p) + (U.card : ℝ) := by
  apply retained_support_pmoment S U z p e W hp he hW
  intro i hi hui
  have hsum : (∑ r ∈ Finset.range (n+1), F r i) =
      ∑ r ∈ Finset.range m, F r i := by
    apply Finset.sum_subset (Finset.range_mono hn)
    intro r hr hnr
    exact hU i hui r (Nat.le_of_not_lt (fun h => hnr (Finset.mem_range.mpr h)))
      (Finset.mem_range.mp hr)
  rw [Finset.sum_range_succ] at hsum
  apply retained_coordinate_lower F e (z i) he n i _ (hS i hi)
  rw [hsum]
  exact hlist i

#print axioms retained_support_of_lists

/-- Combine the actual clipping support bound with the occurrence
and degree bounds of each unprocessed layer. -/
theorem retained_support_degree_bound {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (F : ℕ → ι → ℝ) (z : ι → ℝ) (m n : ℕ) (hn : n+1 ≤ m)
    (p e W : ℝ) (hp : 0 < p) (he : 0 < e) (S : Finset ι)
    (L : Finset α) (U : α → Finset ι) (K D : α → ℕ)
    (hW : (∑ i : ι, |z i| ^ p) ≤ W)
    (hlist : ∀ i, |z i - ∑ r ∈ Finset.range m, F r i| ≤ e/2)
    (hU : ∀ i ∉ L.biUnion U, ∀ r, n+1 ≤ r → r < m → F r i = 0)
    (hS : ∀ i ∈ S, accumulated F (fun r => (2:ℝ)^r*e) (n+1) i ≠ 0)
    (hdeg : ∀ r ∈ L, (U r).card ≤ K r * D r) :
    (S.card : ℝ) ≤ W / ((e/2)^p) + (∑ r ∈ L, (K r : ℝ)*(D r : ℝ)) := by
  have h := retained_support_of_lists F z m n hn p e W hp he S (L.biUnion U)
    hW hlist hU hS
  have hc := layer_union_card L U (fun r => K r * D r) hdeg
  have hc' : ((L.biUnion U).card : ℝ) ≤
      ∑ r ∈ L, (K r : ℝ)*(D r : ℝ) := by exact_mod_cast hc
  linarith

#print axioms retained_support_degree_bound

/-- A bound for the family at a fixed address implies the global
bound: every retained record has a nonempty support, so is counted
at at least one address. No disjointness of record families is needed. -/
theorem address_count_global {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ρ]
    (records : Finset ρ) (atAddress : ι → Finset ρ) (B : ℕ)
    (hcover : ∀ r ∈ records, ∃ i, r ∈ atAddress i)
    (hB : ∀ i, (atAddress i).card ≤ B) :
    records.card ≤ Fintype.card ι * B := by
  classical
  have hsub : records ⊆ Finset.univ.biUnion atAddress := by
    intro r hr
    obtain ⟨i, hi⟩ := hcover r hr
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  calc
    _ ≤ (Finset.univ.biUnion atAddress).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ι).card * B :=
      neighborhood_union_bound Finset.univ atAddress B (fun i _ => hB i)
    _ = _ := by simp

#print axioms address_count_global


/-- Componentwise clipping agrees with clipping the total sum whenever
the scalar contributions have pairwise disjoint supports. -/
theorem clip_finset_sum_disjoint {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℝ) (t : ℝ)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a = 0 ∨ f b = 0) :
    clip t (∑ a ∈ S, f a) = ∑ a ∈ S, clip t (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold clip
    split_ifs <;> rfl
  | @insert a S ha ih =>
    have hS : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → f b = 0 ∨ f c = 0 :=
      fun b hb c hc hbc => h b (Finset.mem_insert_of_mem hb) c
        (Finset.mem_insert_of_mem hc) hbc
    have hz : f a = 0 ∨ (∑ b ∈ S, f b) = 0 := by
      by_cases hfa : f a = 0
      · exact Or.inl hfa
      · apply Or.inr
        apply Finset.sum_eq_zero
        intro b hb
        have hab : a ≠ b := fun hab => ha (hab ▸ hb)
        exact (h a (Finset.mem_insert_self _ _) b
          (Finset.mem_insert_of_mem hb) hab).resolve_left hfa
    rw [Finset.sum_insert ha, Finset.sum_insert ha, clip_add_disjoint _ _ _ hz, ih hS]

#print axioms clip_finset_sum_disjoint

/-- A two-step closed neighborhood has at most D squared labels.
The argument allows repeated labels and does not require regular graphs. -/
theorem two_step_neighborhood_bound {α : Type*} [DecidableEq α]
    (N : α → Finset α) (D : ℕ) (hN : ∀ a, (N a).card ≤ D) (a : α) :
    ((N a).biUnion N).card ≤ D^2 := by
  calc
    _ ≤ (N a).card * D := neighborhood_union_bound (N a) N D (fun b _ => hN b)
    _ ≤ D * D := Nat.mul_le_mul_right D (hN a)
    _ = _ := by ring

#print axioms two_step_neighborhood_bound

/-- Abstract enumeration of sequential encoding choices. The state may
store the entire partial record, so choices can depend on earlier choices. -/
def encodingReachable {α : Type*} [DecidableEq α]
    (initial : Finset α) (next : ℕ → α → Finset α) : ℕ → Finset α
  | 0 => initial
  | n+1 => (encodingReachable initial next n).biUnion (next n)

/-- Cardinality of dependent encodings is bounded by the product of the
branching bounds, with no independence assumption. -/
theorem encoding_reachable_count {α : Type*} [DecidableEq α]
    (initial : Finset α) (next : ℕ → α → Finset α)
    (B : ℕ → ℕ) (hB : ∀ n a, (next n a).card ≤ B n) (n : ℕ) :
    (encodingReachable initial next n).card ≤
      initial.card * ∏ r ∈ Finset.range n, B r := by
  induction n with
  | zero => simp [encodingReachable]
  | succ n ih =>
    change ((encodingReachable initial next n).biUnion (next n)).card ≤ _
    calc
      _ ≤ (encodingReachable initial next n).card * B n :=
        neighborhood_union_bound (encodingReachable initial next n) (next n)
          (B n) (fun a _ => hB n a)
      _ ≤ (initial.card * ∏ r ∈ Finset.range n, B r) * B n :=
        Nat.mul_le_mul_right (B n) ih
      _ = _ := by rw [Finset.prod_range_succ, mul_assoc]

#print axioms encoding_reachable_count

/-- Uniform branching bound for one-layer encodings, with an initial
address and one coefficient choice per occurrence absorbed in B.
The actual tree-to-encoding injection remains a separate obligation. -/
theorem encoding_uniform_count {α : Type*} [DecidableEq α]
    (initial : Finset α) (next : ℕ → α → Finset α)
    (B : ℕ) (hB : ∀ n a, (next n a).card ≤ B) (n : ℕ) :
    (encodingReachable initial next n).card ≤ initial.card * B^n := by
  simpa using encoding_reachable_count initial next (fun _ => B) hB n

#print axioms encoding_uniform_count


/-- A root at a specified address is described by its label and coefficient. -/
def rootedInitial {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : α → Finset α) (alphabet : Finset β) (i : α) :
    Finset (List (α × β)) :=
  ((N i).product alphabet).image (fun b => [b])

/-- Grow a rooted traversal by appending one occurrence. Its parent
is any earlier occurrence, and its label is at distance at most two
from the parent. Lists retain multiplicities and the order. -/
def rootedNext {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : α → Finset α) (alphabet : Finset β) (K : ℕ)
    (s : List (α × β)) : Finset (List (α × β)) :=
  if s.length ≤ K then
    (s.toFinset.biUnion (fun a =>
      ((N a.1).biUnion N).product alphabet)).image (fun b => s ++ [b])
  else ∅

theorem rooted_initial_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : α → Finset α) (alphabet : Finset β) (D Q : ℕ)
    (hN : ∀ a, (N a).card ≤ D) (hQ : alphabet.card ≤ Q) (i : α) :
    (rootedInitial N alphabet i).card ≤ D * Q := by
  unfold rootedInitial
  calc
    _ ≤ ((N i).product alphabet).card := Finset.card_image_le
    _ = (N i).card * alphabet.card := Finset.card_product _ _
    _ ≤ D * Q := Nat.mul_le_mul (hN i) hQ

#print axioms rooted_initial_count

theorem rooted_next_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : α → Finset α) (alphabet : Finset β) (K D Q : ℕ)
    (hN : ∀ a, (N a).card ≤ D) (hQ : alphabet.card ≤ Q)
    (s : List (α × β)) :
    (rootedNext N alphabet K s).card ≤ K * (D^2 * Q) := by
  unfold rootedNext
  split_ifs with hs
  · have hs' : s.toFinset.card ≤ s.length := by
      exact?
    have hb : ∀ a : α × β,
        (((N a.1).biUnion N).product alphabet).card ≤ D^2 * Q := by
      intro a
      calc
        _ = ((N a.1).biUnion N).card * alphabet.card := Finset.card_product _ _
        _ ≤ D^2 * Q := Nat.mul_le_mul (two_step_neighborhood_bound N D hN a.1) hQ
    calc
      _ ≤ (s.toFinset.biUnion (fun a =>
          ((N a.1).biUnion N).product alphabet)).card := Finset.card_image_le
      _ ≤ s.toFinset.card * (D^2 * Q) :=
        neighborhood_union_bound _ _ _ (fun a _ => hb a)
      _ ≤ K * (D^2 * Q) := Nat.mul_le_mul_right _ (hs'.trans hs)
  · simp

#print axioms rooted_next_count

/-- One-layer rooted traversals with n+1 occurrences: at most DQ
choices initially, then at most KD²Q choices per appended occurrence.
The enumeration is concrete rather than a postulated local bound. -/
theorem rooted_traversal_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : α → Finset α) (alphabet : Finset β) (K D Q : ℕ)
    (hN : ∀ a, (N a).card ≤ D) (hQ : alphabet.card ≤ Q) (i : α) (n : ℕ) :
    (encodingReachable (rootedInitial N alphabet i)
      (fun _ => rootedNext N alphabet K) n).card ≤
        (D*Q) * (K*(D^2*Q))^n := by
  exact (encoding_uniform_count (rootedInitial N alphabet i)
    (fun _ => rootedNext N alphabet K) (K*(D^2*Q))
    (fun _ s => rooted_next_count N alphabet K D Q hN hQ s) n).trans
      (Nat.mul_le_mul_right _ (rooted_initial_count N alphabet D Q hN hQ i))

#print axioms rooted_traversal_count

/-- Every permitted extension of a reachable prefix belongs to the
next enumeration. In particular repeated labels are not discarded. -/
theorem rooted_traversal_extend {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : α → Finset α) (alphabet : Finset β) (K : ℕ)
    (i : α) (n : ℕ) (s : List (α × β)) (a b : α × β)
    (hs : s ∈ encodingReachable (rootedInitial N alphabet i)
      (fun _ => rootedNext N alphabet K) n)
    (hK : s.length ≤ K) (ha : a ∈ s)
    (hb : b.1 ∈ (N a.1).biUnion N) (hc : b.2 ∈ alphabet) :
    s ++ [b] ∈ encodingReachable (rootedInitial N alphabet i)
      (fun _ => rootedNext N alphabet K) (n+1) := by
  change s ++ [b] ∈ (encodingReachable (rootedInitial N alphabet i)
    (fun _ => rootedNext N alphabet K) n).biUnion (rootedNext N alphabet K)
  apply Finset.mem_biUnion.mpr
  refine ⟨s, hs, ?_⟩
  rw [rootedNext, if_pos hK]
  apply Finset.mem_image.mpr
  refine ⟨b, ?_, rfl⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨a, by simpa using ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩

#print axioms rooted_traversal_extend


/-- Connectivity, expressed by finite paths inside V, implies that every
proper subset containing the root has an edge to its complement. -/
theorem rooted_cut_edge {γ : Type*} [DecidableEq γ]
    (V S : Finset γ) (r : γ) (adj : γ → γ → Prop)
    (hsub : S ⊆ V) (hr : r ∈ S) (hne : S ≠ V)
    (hconn : ∀ b ∈ V, Relation.ReflTransGen
      (fun a b => a ∈ V ∧ b ∈ V ∧ adj a b) r b) :
    ∃ a ∈ S, ∃ b ∈ V, b ∉ S ∧ adj a b := by
  classical
  by_contra hn
  apply hne
  apply Finset.Subset.antisymm hsub
  intro b hb
  have hp := hconn b hb
  induction hp with
  | refl => exact hr
  | tail _ hab ih =>
    by_contra hout
    exact hn ⟨_, ih hab.1, _, hab.2.1, hout, hab.2.2⟩

#print axioms rooted_cut_edge

/-- Rooted traversal enumeration covers every connected finite
occurrence set, even when distinct occurrences carry identical labels
and coefficients. The occurrence identities are kept in S and s;
only the encoded list forgets them. -/
theorem rooted_connected_traversal {γ α β : Type*}
    [DecidableEq γ] [DecidableEq α] [DecidableEq β]
    (V : Finset γ) (r : γ) (hr : r ∈ V)
    (lab : γ → α × β) (N : α → Finset α) (alphabet : Finset β)
    (i : α) (K : ℕ) (hK : V.card ≤ K)
    (hroot : (lab r).1 ∈ N i)
    (hcoef : ∀ a ∈ V, (lab a).2 ∈ alphabet)
    (hconn : ∀ b ∈ V, Relation.ReflTransGen
      (fun a b => a ∈ V ∧ b ∈ V ∧
        (lab b).1 ∈ (N (lab a).1).biUnion N) r b) :
    ∃ s : List γ, s.toFinset = V ∧ s.length = V.card ∧
      s.map lab ∈ encodingReachable (rootedInitial N alphabet i)
        (fun _ => rootedNext N alphabet K) (V.card-1) := by
  classical
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hstep : ∀ n : ℕ, n+1 ≤ V.card →
      ∃ s : List γ, s.toFinset ⊆ V ∧ r ∈ s.toFinset ∧
        s.toFinset.card = n+1 ∧ s.length = n+1 ∧
        s.map lab ∈ encodingReachable (rootedInitial N alphabet i)
          (fun _ => rootedNext N alphabet K) n := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[r], ?_, by simp, by simp, by simp, ?_⟩
      · simpa using hr
      · change [lab r] ∈ rootedInitial N alphabet i
        unfold rootedInitial
        exact Finset.mem_image.mpr ⟨lab r,
          Finset.mem_product.mpr ⟨hroot, hcoef r hr⟩, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨s, hs, hrs, hcard, hlen, henc⟩ :=
        ih (by omega)
      have hne : s.toFinset ≠ V := by
        intro he
        rw [he] at hcard
        omega
      obtain ⟨a, ha, b, hb, hbn, hab⟩ :=
        rooted_cut_edge V s.toFinset r
          (fun a b => (lab b).1 ∈ (N (lab a).1).biUnion N)
          hs hrs hne hconn
      have hset : (s ++ [b]).toFinset = insert b s.toFinset := by
        ext x
        simp [or_comm]
      refine ⟨s ++ [b], ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]
        intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact h ▸ hb
        · exact hs h
      · rw [hset]
        exact Finset.mem_insert_of_mem hrs
      · rw [hset, Finset.card_insert_of_not_mem hbn, hcard]
      · simp [hlen]
      · rw [List.map_append, List.map_singleton]
        apply rooted_traversal_extend N alphabet K i n (s.map lab)
          (lab a) (lab b) henc
        · rw [List.length_map, hlen]
          omega
        · exact List.mem_map.mpr ⟨a, by simpa using ha, rfl⟩
        · exact hab
        · exact hcoef b hb
  obtain ⟨s, hs, _, hc, hl, he⟩ := hstep (V.card-1) (by omega)
  have heq : s.toFinset = V := Finset.eq_of_subset_of_card_le hs (by omega)
  exact ⟨s, heq, by omega, he⟩

#print axioms rooted_connected_traversal


/-- The collection of decoded rooted records at an address.
Decoding may identify different ordered encodings; its image can
only decrease the number of records. -/
def rootedFamily {α β ρ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ρ]
    (N : α → Finset α) (alphabet : Finset β) (K : ℕ)
    (i : α) (u : ℕ) (decode : List (α × β) → ρ) : Finset ρ :=
  (encodingReachable (rootedInitial N alphabet i)
    (fun _ => rootedNext N alphabet K) (u-1)).image decode

/-- The actual one-layer collection at a fixed address has the
required exponential bound, without requiring distinct labels. -/
theorem rooted_family_count {α β ρ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq ρ]
    (N : α → Finset α) (alphabet : Finset β) (K D Q : ℕ)
    (hN : ∀ a, (N a).card ≤ D) (hQ : alphabet.card ≤ Q)
    (i : α) (u : ℕ) (decode : List (α × β) → ρ) :
    (rootedFamily N alphabet K i u decode).card ≤
      (D*Q) * (K*(D^2*Q))^(u-1) := by
  unfold rootedFamily
  exact Finset.card_image_le.trans
    (rooted_traversal_count N alphabet K D Q hN hQ i (u-1))

#print axioms rooted_family_count

/-- Every connected component is represented by an actual member of
the finite decoded collection. The decoder is fixed across all
components; it must depend only on the occurrence data. -/
theorem rooted_family_covers {γ α β ρ : Type*}
    [DecidableEq γ] [DecidableEq α] [DecidableEq β] [DecidableEq ρ]
    (V : Finset γ) (r : γ) (hr : r ∈ V)
    (lab : γ → α × β) (N : α → Finset α) (alphabet : Finset β)
    (i : α) (K : ℕ) (hK : V.card ≤ K)
    (hroot : (lab r).1 ∈ N i)
    (hcoef : ∀ a ∈ V, (lab a).2 ∈ alphabet)
    (hconn : ∀ b ∈ V, Relation.ReflTransGen
      (fun a b => a ∈ V ∧ b ∈ V ∧
        (lab b).1 ∈ (N (lab a).1).biUnion N) r b)
    (decode : List (α × β) → ρ) (record : ρ)
    (hdecode : ∀ s : List γ, s.toFinset = V → s.length = V.card →
      decode (s.map lab) = record) :
    record ∈ rootedFamily N alphabet K i V.card decode := by
  obtain ⟨s, hs, hl, he⟩ := rooted_connected_traversal V r hr lab N
    alphabet i K hK hroot hcoef hconn
  exact Finset.mem_image.mpr ⟨s.map lab, he, hdecode s hs hl⟩

#print axioms rooted_family_covers


/-- When a parent record is already known, an attached child is
enumerated by choosing one address in the parent's support and then
one rooted child record at that address. -/
def attachedFamily {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]
    (parentSupport : Finset ι) (rooted : ι → Finset ρ) : Finset ρ :=
  parentSupport.biUnion rooted

theorem attached_family_count {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]
    (parentSupport : Finset ι) (rooted : ι → Finset ρ) (R B : ℕ)
    (hR : parentSupport.card ≤ R) (hB : ∀ i, (rooted i).card ≤ B) :
    (attachedFamily parentSupport rooted).card ≤ R * B := by
  exact (neighborhood_union_bound parentSupport rooted B
    (fun i _ => hB i)).trans (Nat.mul_le_mul_right B hR)

#print axioms attached_family_count

/-- An actual child intersecting the parent is in the enumerated
family, provided its rooted representation is available at every
address of its support. -/
theorem attached_family_covers {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]
    (parentSupport childSupport : Finset ι) (rooted : ι → Finset ρ)
    (child : ρ) (hinter : (parentSupport ∩ childSupport).Nonempty)
    (hroot : ∀ i ∈ childSupport, child ∈ rooted i) :
    child ∈ attachedFamily parentSupport rooted := by
  obtain ⟨i, hi⟩ := hinter
  have h := Finset.mem_inter.mp hi
  exact Finset.mem_biUnion.mpr ⟨i, h.1, hroot i h.2⟩

#print axioms attached_family_covers

/-- The cost of attaching a one-layer component to a deeper record.
The size R of the parent's retained support multiplies, rather
than exponentiates, the child's rooted encoding bound. -/
theorem attach_shallow_count {α β ρ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq ρ]
    (N : α → Finset α) (alphabet : Finset β) (K D Q R u : ℕ)
    (hN : ∀ a, (N a).card ≤ D) (hQ : alphabet.card ≤ Q)
    (parentSupport : Finset α) (hR : parentSupport.card ≤ R)
    (decode : List (α × β) → ρ) :
    (attachedFamily parentSupport
      (fun i => rootedFamily N alphabet K i u decode)).card ≤
      R * ((D*Q) * (K*(D^2*Q))^(u-1)) := by
  exact attached_family_count parentSupport
    (fun i => rootedFamily N alphabet K i u decode) R _
    hR (fun i => rooted_family_count N alphabet K D Q hN hQ i u decode)

#print axioms attach_shallow_count

/-- A shallow parent with at most K occurrences has at most KD
addresses, hence attachment of a deeper record incurs at most
the factor KD. This is the reverse direction of the manuscript's
bipartite tree counting argument. -/
theorem attach_deep_count {α γ ρ : Type*}
    [DecidableEq α] [DecidableEq γ] [DecidableEq ρ]
    (occ : Finset γ) (lab : γ → α) (N : α → Finset α)
    (K D B : ℕ) (hK : occ.card ≤ K) (hN : ∀ a, (N a).card ≤ D)
    (rooted : α → Finset ρ) (hB : ∀ i, (rooted i).card ≤ B) :
    (attachedFamily (occ.biUnion (fun a => N (lab a))) rooted).card ≤
      (K*D)*B := by
  apply attached_family_count _ rooted (K*D) B _ hB
  exact (neighborhood_union_bound occ (fun a => N (lab a)) D
    (fun a _ => hN (lab a))).trans (Nat.mul_le_mul_right D hK)

#print axioms attach_deep_count

/-- Enumeration of a fixed rooted tree by extending partial records.
The next-choice sets may depend on the complete previously decoded
state, including its retained supports. Each nonroot vertex costs
one attachment address and its own rooted-record count. -/
theorem attachment_tree_count {ρ : Type*} [DecidableEq ρ]
    (initial : Finset ρ) (next : ℕ → ρ → Finset ρ)
    (A B : ℕ → ℕ) (C : ℕ)
    (hC : initial.card ≤ C)
    (hstep : ∀ n s, (next n s).card ≤ A n * B n)
    (n : ℕ) :
    (encodingReachable initial next n).card ≤
      C * ∏ k ∈ Finset.range n, (A k * B k) := by
  exact (encoding_reachable_count initial next (fun k => A k * B k)
    hstep n).trans (Nat.mul_le_mul_right _ hC)

#print axioms attachment_tree_count

end PTGraphs

