import LPChunks.RecordProvenance

open Finset
namespace PTGraphs

/-- A nonnegative mass over a union counts repeated outputs only once. -/
theorem union_mass_le {A B : Type*} [DecidableEq B]
    (S : Finset A) (f : A → Finset B) (w : B → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ S.biUnion f, w x ≤ ∑ a ∈ S, ∑ x ∈ f a, w x := by
  have e : S.biUnion f = (S.sigma f).image Sigma.snd := by
    ext x
    simp [mem_biUnion]
  rw [e, Finset.sum_sigma' S f (fun _ x => w x)]
  exact Finset.sum_image_le_of_nonneg fun x _ => hw x

variable {I R : Type*} [DecidableEq R]

/-- A record can be a new component or an already decoded deeper record.
The address sets include the retained supports of deeper records. -/
def layerNext (U : R → Finset I) (F : I → Finset R) (K D : ℕ)
    (s : List R) : Finset (List R) :=
  if s.toFinset.card ≤ K then
    (s.toFinset.biUnion fun a =>
      if (U a).card ≤ D then (U a).biUnion F else ∅).image (fun b => s ++ [b])
  else ∅

def layerCodes (U : R → Finset I) (F : I → Finset R) (K D : ℕ)
    (i : I) (n : ℕ) : Finset (List R) :=
  encodingReachable ((F i).image fun a => [a]) (fun _ => layerNext U F K D) n

noncomputable def codeMass (w : R → ℝ) (s : List R) :=
  Real.exp (-(s.map w).sum)

/-- Each step pays one address and one parent choice. The rooted mass
bound sums over all profiles at once. -/
theorem layer_next_mass (U : R → Finset I) (F : I → Finset R) (K D : ℕ)
    (w : R → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ i, ∑ b ∈ F i, Real.exp (-w b) ≤ q)
    (s : List R) :
    ∑ t ∈ layerNext U F K D s, codeMass w t ≤
      codeMass w s * (K * (D * q)) := by
  have h0 : ∀ t, 0 ≤ codeMass w t := fun _ => (Real.exp_pos _).le
  unfold layerNext
  split
  next hs =>
    refine (sum_image_le_of_nonneg (fun t _ => h0 t)).trans ?_
    have he (b : R) : codeMass w (s ++ [b]) = codeMass w s * Real.exp (-w b) := by
      simp [codeMass, neg_add, Real.exp_add, mul_comm]
    simp_rw [he, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (h0 s)
    refine (union_mass_le _ _ _ (fun _ => (Real.exp_pos _).le)).trans ?_
    refine le_trans (b := ∑ _a ∈ s.toFinset, (D : ℝ)*q) ?_ ?_
    · apply sum_le_sum
      intro a _
      split
      next ha =>
        refine (union_mass_le _ _ _ (fun _ => (Real.exp_pos _).le)).trans ?_
        refine (sum_le_sum (fun i _ => hf i)).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hq
      next => simp; positivity
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  next =>
    rw [sum_empty]
    exact mul_nonneg (h0 s) (by positivity)

theorem layer_codes_mass (U : R → Finset I) (F : I → Finset R) (K D : ℕ)
    (w : R → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ i, ∑ b ∈ F i, Real.exp (-w b) ≤ q) (i : I) (n : ℕ) :
    ∑ s ∈ layerCodes U F K D i n, codeMass w s ≤ q * (K * (D*q))^n := by
  induction n with
  | zero =>
    simp only [layerCodes,encodingReachable,pow_zero,mul_one]
    refine (sum_image_le_of_nonneg (fun _ _ => (Real.exp_pos _).le)).trans ?_
    simpa [codeMass] using hf i
  | succ n ih =>
    change ∑ t ∈ (layerCodes U F K D i n).biUnion (layerNext U F K D), codeMass w t ≤ _
    refine (union_mass_le _ _ _ (fun _ => (Real.exp_pos _).le)).trans ?_
    refine (sum_le_sum (fun s _ => layer_next_mass U F K D w q hq hf s)).trans ?_
    rw [← Finset.sum_mul,pow_succ,← mul_assoc q]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

#print axioms union_mass_le
#print axioms layer_next_mass
#print axioms layer_codes_mass

/-- Traversal of an actual overlapping family. The vertices are
occurrences. Equal decoded records are allowed. -/
theorem layer_connected_cover [DecidableEq I] {γ : Type*} [DecidableEq γ]
    (U : R → Finset I) (F : I → Finset R) (K D : ℕ)
    (V : Finset γ) (r : γ) (hr : r ∈ V) (lab : γ → R)
    (i : I) (hK : V.card ≤ K) (hroot : i ∈ U (lab r))
    (hD : ∀ a ∈ V, (U (lab a)).card ≤ D)
    (hf : ∀ a ∈ V, ∀ j ∈ U (lab a), lab a ∈ F j)
    (hconn : ∀ b ∈ V, Relation.ReflTransGen
      (fun a b => a ∈ V ∧ b ∈ V ∧ (U (lab a) ∩ U (lab b)).Nonempty) r b) :
    ∃ s : List γ, s.toFinset = V ∧ s.length = V.card ∧
      s.map lab ∈ layerCodes U F K D i (V.card-1) := by
  classical
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hstep : ∀ n : ℕ, n+1 ≤ V.card →
      ∃ s : List γ, s.toFinset ⊆ V ∧ r ∈ s.toFinset ∧
        s.toFinset.card = n+1 ∧ s.length = n+1 ∧
        s.map lab ∈ layerCodes U F K D i n := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[r], ?_, by simp, by simp, by simp, ?_⟩
      · simpa using hr
      · exact mem_image.mpr ⟨lab r,hf r hr i hroot,rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨s,hs,hrs,hcard,hlen,henc⟩ := ih (by omega)
      have hne : s.toFinset ≠ V := by
        intro he
        rw [he] at hcard
        omega
      obtain ⟨a,ha,b,hb,hbn,j,hj⟩ :=
        rooted_cut_edge V s.toFinset r
          (fun a b => (U (lab a) ∩ U (lab b)).Nonempty) hs hrs hne hconn
      have hset : (s ++ [b]).toFinset = insert b s.toFinset := by
        ext x
        simp [or_comm]
      refine ⟨s ++ [b], ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]
        exact insert_subset hb hs
      · rw [hset]
        exact mem_insert_of_mem hrs
      · rw [hset,card_insert_of_not_mem hbn,hcard]
      · simp [hlen]
      · rw [List.map_append,List.map_singleton]
        change _ ∈ (layerCodes U F K D i n).biUnion (layerNext U F K D)
        refine mem_biUnion.mpr ⟨s.map lab,henc,?_⟩
        have hk : (s.map lab).toFinset.card ≤ K := by
          refine (List.toFinset_card_le _).trans ?_
          rw [List.length_map,hlen]
          omega
        rw [layerNext,if_pos hk]
        refine mem_image.mpr ⟨lab b,?_,rfl⟩
        refine mem_biUnion.mpr ⟨lab a,?_,?_⟩
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,List.mem_toFinset.mp ha,rfl⟩)
        · rw [if_pos (hD a (hs ha))]
          exact mem_biUnion.mpr ⟨j,(mem_inter.mp hj).1,hf b hb j (mem_inter.mp hj).2⟩
  obtain ⟨s, hs, _, hc, hl, he⟩ := hstep (V.card-1) (by omega)
  exact ⟨s, eq_of_subset_of_card_le hs (by omega), by omega, he⟩

#print axioms layer_connected_cover


/-- Sum over all lengths and all distributions of the profile among
vertices. No choice of a labelled tree or partition is fixed in advance. -/
theorem layer_total_mass (U : R → Finset I) (F : I → Finset R) (K D : ℕ)
    (w : R → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ i, ∑ b ∈ F i, Real.exp (-w b) ≤ q)
    (hk : (K : ℝ)*q ≤ 1) (hd : (K : ℝ)*(D*q) ≤ 1) (i : I) :
    ∑ s ∈ (range K).biUnion (layerCodes U F K D i), codeMass w s ≤ 1 := by
  refine (union_mass_le _ _ _ (fun _ => (Real.exp_pos _).le)).trans ?_
  refine le_trans (b := ∑ _n ∈ range K, q) ?_ ?_
  · apply sum_le_sum
    intro n _
    refine (layer_codes_mass U F K D w q hq hf i n).trans ?_
    exact mul_le_of_le_one_right hq (pow_le_one₀ (by positivity) hd)
  · simpa only [sum_const,card_range,nsmul_eq_mul] using hk

/-- Cap the total additive cost and decode the lists. This gives the
rooted exponential bound even if the decoder identifies many lists. -/
theorem layer_decoded_count {B : Type*} [DecidableEq B]
    (U : R → Finset I) (F : I → Finset R) (K D : ℕ)
    (w : R → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ i, ∑ b ∈ F i, Real.exp (-w b) ≤ q)
    (hk : (K : ℝ)*q ≤ 1) (hd : (K : ℝ)*(D*q) ≤ 1)
    (i : I) (L : ℝ) (decode : List R → B) :
    let codes := (range K).biUnion (layerCodes U F K D i)
    (((codes.filter (fun s => (s.map w).sum ≤ L)).image decode).card : ℝ) ≤ Real.exp L := by
  intro codes
  let T := codes.filter (fun s => (s.map w).sum ≤ L)
  refine le_trans (Nat.cast_le.mpr (card_image_le (s := T) (f := decode))) ?_
  have bound : (T.card : ℝ) * Real.exp (-L) ≤ 1 := by
    calc
      _ = ∑ _s ∈ T, Real.exp (-L) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ s ∈ T, codeMass w s := by
        apply sum_le_sum
        intro s hs
        exact Real.exp_le_exp.mpr (neg_le_neg (mem_filter.mp hs).2)
      _ ≤ ∑ s ∈ codes, codeMass w s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ 1 := layer_total_mass U F K D w q hq hf hk hd i
  rw [Real.exp_neg,← div_eq_mul_inv] at bound
  simpa only [one_mul] using (div_le_iff₀ (Real.exp_pos L)).mp bound

#print axioms layer_total_mass
#print axioms layer_decoded_count

/-- Decode both the clipped values and the entire profile of a mixed list. -/
noncomputable def decodeLayer {J : Type*} (P : R → I → ℝ) (ν : R → J → ℕ)
    (θ : ℝ) (s : List R) : (I → ℝ) × (J → ℕ) :=
  (fun i => clip θ ((s.map (fun b => P b i)).sum),
   fun j => (s.map (fun b => ν b j)).sum)

/-- Coverage with a fixed decoder and a fixed cost cap for all inputs.
The occurrence set may contain different vertices with identical records. -/
theorem layer_actual_decoding [DecidableEq I] {γ J : Type*} [DecidableEq γ]
    (U : R → Finset I) (F : I → Finset R) (K D : ℕ)
    (V : Finset γ) (r : γ) (hr : r ∈ V) (lab : γ → R)
    (i : I) (hK : V.card ≤ K) (hroot : i ∈ U (lab r))
    (hD : ∀ a ∈ V, (U (lab a)).card ≤ D)
    (hf : ∀ a ∈ V, ∀ j ∈ U (lab a), lab a ∈ F j)
    (hconn : ∀ b ∈ V, supportReach V (fun a => U (lab a)) r b)
    (P : R → I → ℝ) (ν : R → J → ℕ) (θ : ℝ)
    (w : R → ℝ) (L : ℝ) (hL : ∑ a ∈ V, w (lab a) ≤ L) :
    letI : DecidableEq ((I → ℝ) × (J → ℕ)) := Classical.decEq _
    let codes := (range K).biUnion (layerCodes U F K D i)
    (clippedRecord (fun a => P (lab a)) θ V, mergedProfile (fun a => ν (lab a)) V) ∈
      (codes.filter (fun s => (s.map w).sum ≤ L)).image (decodeLayer P ν θ) := by
  classical
  letI : DecidableEq ((I → ℝ) × (J → ℕ)) := Classical.decEq _
  obtain ⟨s,hs,hl,hc⟩ := layer_connected_cover U F K D V r hr lab i hK hroot hD hf hconn
  have he {A : Type} [AddCommMonoid A] (g : R → A) :
      ((s.map lab).map g).sum = ∑ a ∈ V, g (lab a) := by
    rw [List.map_map]
    have e := occurrence_list_sum (g ∘ lab) s (by rw [hs,hl])
    rw [hs] at e
    exact e
  refine mem_image.mpr ⟨s.map lab,mem_filter.mpr ⟨?_,(he w).trans_le hL⟩,?_⟩
  · have hv := Finset.card_pos.mpr (show V.Nonempty from ⟨r,hr⟩)
    exact mem_biUnion.mpr ⟨V.card-1,mem_range.mpr (by omega),hc⟩
  · apply Prod.ext
    · funext j
      exact congrArg (clip θ) (he (fun b => P b j))
    · funext j
      exact he (fun b => ν b j)

#print axioms layer_actual_decoding

variable {J : Type*} [Fintype J]

noncomputable def layerCost (L : J → ℝ) (ν : J → ℕ) :=
  ∑ j, (ν j : ℝ) * L j

omit [DecidableEq R] in
/-- Additivity is over occurrences, even when their values coincide. -/
theorem decoded_layer_cost (P : R → I → ℝ) (ν : R → J → ℕ)
    (θ : ℝ) (L : J → ℝ) (s : List R) :
    layerCost L (decodeLayer P ν θ s).2 =
      (s.map (fun b => layerCost L (ν b))).sum := by
  induction s with
  | nil => simp [layerCost,decodeLayer]
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp [layerCost,decodeLayer,add_mul,Finset.sum_add_distrib]

/-- Transfer a rooted mass bound to the next depth. Each incoming
record pays for a parent and an address from its own profile. -/
theorem decoded_layer_mass (U : R → Finset I) (F : I → Finset R) (K D : ℕ)
    (P : R → I → ℝ) (ν : R → J → ℕ) (θ : ℝ) (L : J → ℝ)
    (hf : ∀ i, ∑ b ∈ F i, Real.exp (-layerCost L (ν b)) ≤ 2)
    (hcharge : ∀ i, ∀ b ∈ F i,
      2*(1+(K : ℝ)*(D+1)) ≤ Real.exp (layerCost L (ν b))) (i : I) :
    letI : DecidableEq ((I → ℝ) × (J → ℕ)) := Classical.decEq _
    let codes := (range K).biUnion (layerCodes U F K D i)
    ∑ b ∈ codes.image (decodeLayer P ν θ), Real.exp (-layerCost (2 • L) b.2) ≤ 1 := by
  classical
  letI : DecidableEq ((I → ℝ) × (J → ℕ)) := Classical.decEq _
  intro codes
  let A : ℝ := 1 + (K : ℝ)*(D+1)
  have hA : 0 < A := by unfold A; positivity
  let w := fun b => layerCost (2 • L) (ν b)
  have hq : ∀ j, ∑ b ∈ F j, Real.exp (-w b) ≤ 1/A := by
    intro j
    calc
      _ ≤ ∑ b ∈ F j, Real.exp (-layerCost L (ν b)) / (2*A) := by
        apply sum_le_sum
        intro b hb
        have he : w b = layerCost L (ν b) + layerCost L (ν b) := by
          simp only [w,layerCost,Pi.smul_apply,smul_eq_mul,← Finset.sum_add_distrib]
          apply sum_congr rfl
          intro k _
          ring
        rw [he,neg_add,Real.exp_add,div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [Real.exp_neg]
        exact (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < 2*A)).mpr (hcharge j b hb)
      _ ≤ 2/(2*A) := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hf j) (inv_nonneg.mpr (by positivity))
      _ = 1/A := by field_simp
  have hk : (K : ℝ)*(1/A) ≤ 1 := by
    rw [mul_one_div,div_le_iff₀ hA,one_mul]
    unfold A
    nlinarith [show 0 ≤ (K : ℝ)*D by positivity]
  have hd : (K : ℝ)*(D*(1/A)) ≤ 1 := by
    rw [← mul_assoc,mul_one_div,div_le_iff₀ hA,one_mul]
    unfold A
    nlinarith [show 0 ≤ (K : ℝ) by positivity]
  refine (sum_image_le_of_nonneg (fun _ _ => (Real.exp_pos _).le)).trans ?_
  simp_rw [decoded_layer_cost]
  exact layer_total_mass U F K D w (1/A) (by positivity) hq hk hd i

#print axioms decoded_layer_cost
#print axioms decoded_layer_mass

/-- Passage from the rooted bound to the global collection at each
prescribed profile. This permits any number of addresses per output. -/
theorem global_layer_profile_bound [Fintype I]
    (F : I → Finset R) (ν : R → J → ℕ) (L : J → ℝ)
    (hf : ∀ i, ∑ b ∈ F i, Real.exp (-layerCost L (ν b)) ≤ 1)
    (a : J → ℕ) :
    letI : DecidableEq (J → ℕ) := Classical.decEq _
    (((univ.biUnion F).filter (fun b => ν b = a)).card : ℝ) ≤
      (Fintype.card I : ℝ) * Real.exp (layerCost L a) := by
  classical
  letI : DecidableEq (J → ℕ) := Classical.decEq _
  let T := (univ.biUnion F).filter (fun b => ν b = a)
  have h : (T.card : ℝ) * Real.exp (-layerCost L a) ≤ (Fintype.card I : ℝ) := by
    calc
      _ = ∑ _b ∈ T, Real.exp (-layerCost L a) := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ b ∈ T, Real.exp (-layerCost L (ν b)) := by
        apply sum_congr rfl
        intro b hb
        rw [(mem_filter.mp hb).2]
      _ ≤ ∑ b ∈ univ.biUnion F, Real.exp (-layerCost L (ν b)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ ∑ i, ∑ b ∈ F i, Real.exp (-layerCost L (ν b)) :=
        union_mass_le _ _ _ (fun _ => (Real.exp_pos _).le)
      _ ≤ ∑ _i : I, (1:ℝ) := sum_le_sum fun i _ => hf i
      _ = _ := by simp
  rw [Real.exp_neg,← div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

#print axioms global_layer_profile_bound

end PTGraphs

namespace PTGraphs
open Finset

/-- A path to a vertex of a component can be taken entirely inside
that component. -/
theorem component_internal_reach {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (v : V) (hv : v ∈ S)
    {b : V} (hb : b ∈ supportComponent S U v) :
    supportReach (supportComponent S U v) U v b := by
  have aux {c : V} (hc : supportReach S U v c) :
      c ∈ supportComponent S U v ∧
        supportReach (supportComponent S U v) U v c := by
    induction hc with
    | refl =>
      exact ⟨support_component_root S U v hv, Relation.ReflTransGen.refl⟩
    | tail _ hedge ih =>
      have hd := support_component_closed S U v _ _ ih.1 hedge.2.1 hedge.2.2
      exact ⟨hd, ih.2.tail ⟨ih.1, hd, hedge.2.2⟩⟩
  exact (aux ((support_component_mem S U v b).1 hb).2).2

/-- Every surviving actual component belongs to the universal rooted
dictionary at each of its retained addresses. -/
theorem component_rooted_dictionary {V I R J : Type*}
    [DecidableEq V] [DecidableEq I] [DecidableEq R]
    (S : Finset V) (U : R → Finset I) (F : I → Finset R)
    (lab : V → R) (P : R → I → ℝ) (ν : R → J → ℕ)
    (θ : ℝ) (K D : ℕ)
    (hK : S.card ≤ K)
    (hD : ∀ v ∈ S, (U (lab v)).card ≤ D)
    (hf : ∀ v ∈ S, ∀ j ∈ U (lab v), lab v ∈ F j)
    (hP : ∀ v ∈ S, ∀ j ∉ U (lab v), P (lab v) j = 0)
    (C : Finset V) (hC : C ∈ supportPartition S (U ∘ lab))
    (i : I) (hi : clippedRecord (P ∘ lab) θ C i ≠ 0) :
    letI : DecidableEq ((I → ℝ) × (J → ℕ)) := Classical.decEq _
    (clippedRecord (P ∘ lab) θ C, mergedProfile (ν ∘ lab) C) ∈
      ((range K).biUnion (layerCodes U F K D i)).image (decodeLayer P ν θ) := by
  classical
  letI : DecidableEq ((I → ℝ) × (J → ℕ)) := Classical.decEq _
  obtain ⟨r, _hr, he⟩ := Finset.mem_image.mp hC
  have hsub : C ⊆ S := by
    intro b hb
    rw [← he] at hb
    exact ((support_component_mem S (U ∘ lab) r b).1 hb).1
  have hiU : i ∈ C.biUnion (U ∘ lab) := by
    by_contra hn
    exact hi (clipped_record_zero_outside (U ∘ lab) (P ∘ lab) θ C i hn
      (fun v hv => hP v (hsub hv)))
  obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hiU
  have hv' : v ∈ supportComponent S (U ∘ lab) r := by rw [he]; exact hv
  have hrv := ((support_component_mem S (U ∘ lab) r v).1 hv').2
  have hCv : C = supportComponent S (U ∘ lab) v :=
    he.symm.trans (support_component_eq_of_reach S (U ∘ lab) hrv)
  have hconn : ∀ b ∈ C, supportReach C (fun a => U (lab a)) v b := by
    rw [hCv]
    intro b hb
    exact component_internal_reach S (U ∘ lab) v (hsub hv) hb
  have hcard : C.card ≤ K := (Finset.card_le_card hsub).trans hK
  have hd := layer_actual_decoding U F K D C v hv lab i hcard hiv
    (fun a ha => hD a (hsub ha)) (fun a ha => hf a (hsub ha)) hconn
    P ν θ (fun _ => (0 : ℝ)) 0 (by simp)
  obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hd
  exact Finset.mem_image.mpr ⟨s, (Finset.mem_filter.mp hs).1, heq⟩

#print axioms component_internal_reach
#print axioms component_rooted_dictionary

end PTGraphs

namespace PTGraphs
open Finset

/-- A nonzero profile pays at least the minimum layer cost. -/
theorem nonzero_layer_cost_lower {J : Type*} [Fintype J]
    (L : J → ℝ) (a : J → ℕ) (A : ℝ)
    (hA : 0 ≤ A) (hL : ∀ j, A ≤ L j) (ha : a ≠ 0) :
    A ≤ layerCost L a := by
  classical
  have hex : ∃ j, a j ≠ 0 := by
    by_contra hn
    apply ha
    funext j
    exact not_ne_iff.mp (fun hj => hn ⟨j,hj⟩)
  obtain ⟨j,hj⟩ := hex
  have hj1 : (1 : ℝ) ≤ (a j : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj)
  have hn (k : J) : 0 ≤ (a k : ℝ)*L k :=
    mul_nonneg (Nat.cast_nonneg _) (hA.trans (hL k))
  calc
    A ≤ L j := hL j
    _ ≤ (a j : ℝ)*L j := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hj1 (hA.trans (hL j))
    _ ≤ layerCost L a := by
      unfold layerCost
      exact Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ j)

/-- The weighted rooted dictionary supplies the LM mass directly.
No partition into profile fibers or further counting estimate is
needed. The minimum layer cost supplies the extra small factor. -/
theorem rooted_lm_mass_direct {I R J : Type*}
    [Fintype I] [DecidableEq R] [Fintype J]
    (F : I → Finset R) (ν : R → J → ℕ) (L : J → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hL : ∀ j, A ≤ L j)
    (hf : ∀ i, ∑ r ∈ F i, Real.exp (-layerCost L (ν r)) ≤ 1)
    (H : Finset R) (hH : H ⊆ (univ.biUnion F))
    (hnz : ∀ r ∈ H, ν r ≠ 0) :
    (∑ r ∈ H, Real.exp (-(Real.sqrt (32*layerCost L (ν r)))^2/16)) ≤
      (Fintype.card I : ℝ)*Real.exp (-A) := by
  classical
  have hc (r : R) (hr : r ∈ H) : A ≤ layerCost L (ν r) :=
    nonzero_layer_cost_lower L (ν r) A hA hL (hnz r hr)
  have hmass : (∑ r ∈ H, Real.exp (-layerCost L (ν r))) ≤
      (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ r ∈ univ.biUnion F, Real.exp (-layerCost L (ν r)) :=
        sum_le_sum_of_subset_of_nonneg hH (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ ∑ i, ∑ r ∈ F i, Real.exp (-layerCost L (ν r)) :=
        union_mass_le _ _ _ (fun _ => (Real.exp_pos _).le)
      _ ≤ ∑ _i : I, (1 : ℝ) := sum_le_sum (fun i _ => hf i)
      _ = _ := by simp
  calc
    _ ≤ ∑ r ∈ H, Real.exp (-layerCost L (ν r))*Real.exp (-A) := by
      apply sum_le_sum
      intro r hr
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (hA.trans (hc r hr)))]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hc r hr]
    _ = (∑ r ∈ H, Real.exp (-layerCost L (ν r)))*Real.exp (-A) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le

#print axioms nonzero_layer_cost_lower
#print axioms rooted_lm_mass_direct

end PTGraphs

namespace PTGraphs
open Finset

/-- Retain the actual component behind every surviving record. -/
theorem profiled_clipping_step_with_origin {V I J : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I) (P : V → I → ℝ)
    (nu : V → J → ℕ) (theta : ℝ)
    (hP : ∀ v ∈ S, ∀ i ∉ U v, P v i = 0) :
    ∃ R : Finset ((I → ℝ) × (J → ℕ)),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i, r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r.1 i) = clip theta (∑ v ∈ S, P v i)) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤ ∑ v ∈ S, nu v j) ∧
      ((∀ v ∈ S, nu v ≠ 0) → ∀ r ∈ R, r.2 ≠ 0) ∧
      (∀ r ∈ R, ∃ C ∈ supportPartition S U,
        r = (clippedRecord P theta C, mergedProfile nu C)) := by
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
  refine ⟨R,?_,?_,?_,?_,?_,?_⟩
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
  · intro r hr
    obtain ⟨C,hC,he⟩ := Finset.mem_image.mp hr
    exact ⟨C,(Finset.mem_filter.mp hC).1,he.symm⟩

/-- A concrete clipping step retains the rooted dictionary membership
at every surviving address, as well as reconstruction and profile conservation. -/
theorem rooted_profiled_clipping_step {V I B J : Type*}
    [DecidableEq V] [DecidableEq I] [DecidableEq B]
    (S : Finset V) (U : B → Finset I) (F : I → Finset B)
    (lab : V → B) (P : B → I → ℝ) (nu : B → J → ℕ)
    (theta : ℝ) (K D : ℕ)
    (hK : S.card ≤ K)
    (hD : ∀ v ∈ S, (U (lab v)).card ≤ D)
    (hf : ∀ v ∈ S, ∀ j ∈ U (lab v), lab v ∈ F j)
    (hP : ∀ v ∈ S, ∀ j ∉ U (lab v), P (lab v) j = 0) :
    letI : DecidableEq ((I → ℝ) × (J → ℕ)) := Classical.decEq _
    ∃ R : Finset ((I → ℝ) × (J → ℕ)),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i,
        r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r.1 i) = clip theta (∑ v ∈ S, P (lab v) i)) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤ ∑ v ∈ S, nu (lab v) j) ∧
      ((∀ v ∈ S, nu (lab v) ≠ 0) → ∀ r ∈ R, r.2 ≠ 0) ∧
      (∀ r ∈ R, ∀ i, r.1 i ≠ 0 →
        r ∈ ((range K).biUnion (layerCodes U F K D i)).image
          (decodeLayer P nu theta)) := by
  classical
  letI : DecidableEq ((I → ℝ) × (J → ℕ)) := Classical.decEq _
  obtain ⟨R,hn,hd,hs,hp,hz,ho⟩ :=
    profiled_clipping_step_with_origin S (U ∘ lab) (P ∘ lab) (nu ∘ lab) theta hP
  refine ⟨R,hn,hd,hs,hp,hz,?_⟩
  intro r hr i hi
  obtain ⟨C,hC,he⟩ := ho r hr
  rw [he] at hi ⊢
  exact component_rooted_dictionary S U F lab P nu theta K D
    hK hD hf hP C hC i hi

#print axioms profiled_clipping_step_with_origin
#print axioms rooted_profiled_clipping_step

end PTGraphs

namespace PTGraphs
open Finset

abbrev ProfiledRecord (I J : Type*) := (I → ℝ) × (J → ℕ)

noncomputable def pairedBandValue {I J : Type*} (f : ℝ → ℝ) :
    ProfiledRecord I J ⊕ ProfiledRecord I J → I → ℝ :=
  Sum.elim (fun r i => f (r.1 i)) (fun r i => -f (r.1 i))

def pairedBandProfile {I J : Type*} :
    ProfiledRecord I J ⊕ ProfiledRecord I J → J → ℕ :=
  Sum.elim Prod.snd Prod.snd

noncomputable def pairedBandSupport {I J : Type*} [Fintype I]
    (f : ℝ → ℝ) (r : ProfiledRecord I J ⊕ ProfiledRecord I J) : Finset I := by
  classical
  exact univ.filter (fun i => pairedBandValue f r i ≠ 0)

/-- A universal dictionary for the paired nonlinear band, constructed from
both input dictionaries rather than from the particular test. -/
noncomputable def pairedRootedDictionary {I J : Type*} [Fintype I]
    (F G : I → Finset (ProfiledRecord I J)) (f : ℝ → ℝ)
    (K D : ℕ) (i : I) : Finset (ProfiledRecord I J) := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  exact ((range K).biUnion
    (layerCodes (pairedBandSupport f) (fun j => (F j).disjSum (G j)) K D i)).image
    (decodeLayer (pairedBandValue f) pairedBandProfile 0)

/-- Isolate the definitional identification of the paired dictionary from
the reconstruction proof. The record equality instance is fixed explicitly. -/
theorem paired_rooted_dictionary_mem {I J : Type*} [Fintype I]
    (F G : I → Finset (ProfiledRecord I J)) (f : ℝ → ℝ)
    (K D : ℕ) (i : I) (r : ProfiledRecord I J) :
    letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
    r ∈ ((range K).biUnion
      (layerCodes (pairedBandSupport f) (fun j => (F j).disjSum (G j)) K D i)).image
        (decodeLayer (pairedBandValue f) pairedBandProfile 0) →
    r ∈ pairedRootedDictionary F G f K D i := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  intro h
  unfold pairedRootedDictionary
  exact h

#print axioms paired_rooted_dictionary_mem

set_option maxHeartbeats 2000000 in
/-- One paired clipping step retains reconstruction, profile conservation,
nonzero profiles and coverage in the same fixed rooted dictionary.
K and D are to be supplied by the concrete layer budgets. -/
theorem paired_rooted_band {I J : Type*} [Fintype I] [DecidableEq I]
    (A B : Finset (ProfiledRecord I J))
    (F G : I → Finset (ProfiledRecord I J)) (f : ℝ → ℝ) (hf : f 0 = 0)
    (K D : ℕ) (hK : A.card + B.card ≤ K)
    (hD : ∀ a ∈ A.disjSum B, (pairedBandSupport f a).card ≤ D)
    (hFA : ∀ r ∈ A, ∀ i, r.1 i ≠ 0 → r ∈ F i)
    (hFB : ∀ r ∈ B, ∀ i, r.1 i ≠ 0 → r ∈ G i)
    (hA : ∀ r ∈ A, ∀ s ∈ A, ∀ i,
      r.1 i ≠ 0 → s.1 i ≠ 0 → r = s)
    (hB : ∀ r ∈ B, ∀ s ∈ B, ∀ i,
      r.1 i ≠ 0 → s.1 i ≠ 0 → r = s)
    (hnA : ∀ r ∈ A, r.2 ≠ 0) (hnB : ∀ r ∈ B, r.2 ≠ 0) :
    ∃ R : Finset (ProfiledRecord I J),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i,
        r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r.1 i) =
        f (∑ r ∈ A, r.1 i) - f (∑ r ∈ B, r.1 i)) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤ (∑ r ∈ A, r.2 j) + ∑ r ∈ B, r.2 j) ∧
      (∀ r ∈ R, r.2 ≠ 0) ∧
      (∀ r ∈ R, ∀ i, r.1 i ≠ 0 → r ∈ pairedRootedDictionary F G f K D i) := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  let S := A.disjSum B
  let P := pairedBandValue (I := I) (J := J) f
  let N := pairedBandProfile (I := I) (J := J)
  let U := pairedBandSupport (I := I) (J := J) f
  let H := fun i => (F i).disjSum (G i)
  have hk : S.card ≤ K := by simpa [S] using hK
  have hsupport : ∀ a ∈ S, ∀ i ∉ U a, P a i = 0 := by
    intro a _ i hi
    by_contra hn
    apply hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  have hcover : ∀ a ∈ S, ∀ i ∈ U a, a ∈ H i := by
    intro a ha i hi
    have hne : P a i ≠ 0 := (Finset.mem_filter.mp hi).2
    cases a with
    | inl r =>
      have hr : r ∈ A := by simpa [S] using ha
      have hv : r.1 i ≠ 0 := by
        intro hz
        exact hne (by simp [P, pairedBandValue, hz, hf])
      simpa [H] using hFA r hr i hv
    | inr r =>
      have hr : r ∈ B := by simpa [S] using ha
      have hv : r.1 i ≠ 0 := by
        intro hz
        exact hne (by simp [P, pairedBandValue, hz, hf])
      simpa [H] using hFB r hr i hv
  obtain ⟨R,hn,hd,hs,hp,hz,hroot⟩ :=
    rooted_profiled_clipping_step S U H id P N 0 K D hk hD hcover hsupport
  refine ⟨R,hn,hd,?_,?_,?_,?_⟩
  · intro i
    have he : (∑ a ∈ S, P a i) =
        (∑ r ∈ A, f (r.1 i)) + ∑ r ∈ B, -f (r.1 i) := by
      change (∑ a ∈ A.disjSum B, P a i) = _
      rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion]
      rw [Finset.sum_map,Finset.sum_map]
      rfl
    have hs' : (∑ r ∈ R, r.1 i) = clip 0 (∑ a ∈ S, P a i) := hs i
    rw [hs',he,Finset.sum_neg_distrib,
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
  · apply hz
    intro a ha
    cases a with
    | inl r => exact hnA r (by simpa [S] using ha)
    | inr r => exact hnB r (by simpa [S] using ha)
  · intro r hr i hi
    have hm := hroot r hr i hi
    exact paired_rooted_dictionary_mem F G f K D i r hm

#print axioms paired_rooted_band

end PTGraphs

namespace PTGraphs
open Finset

/-- A nonzero finite profile contributes at least one occurrence.
This bounds the number of distinct surviving records by the actual
total occurrence budget, independently of the test. -/
theorem profiled_record_card_le {I J : Type*} [Fintype J]
    (A : Finset (ProfiledRecord I J)) (B : J → ℝ)
    (hnz : ∀ r ∈ A, r.2 ≠ 0)
    (hB : ∀ j, ((∑ r ∈ A, r.2 j : ℕ) : ℝ) ≤ B j) :
    (A.card : ℝ) ≤ ∑ j, B j := by
  classical
  have hcard : A.card ≤ ∑ r ∈ A, ∑ j, r.2 j := by
    calc
      A.card = ∑ _r ∈ A, (1 : ℕ) := by simp
      _ ≤ ∑ r ∈ A, ∑ j, r.2 j := by
        apply Finset.sum_le_sum
        intro r hr
        have hex : ∃ j, r.2 j ≠ 0 := by
          by_contra hn
          apply hnz r hr
          funext j
          exact not_ne_iff.mp (fun hj => hn ⟨j,hj⟩)
        obtain ⟨j,hj⟩ := hex
        exact (Nat.one_le_iff_ne_zero.mpr hj).trans
          (Finset.single_le_sum (fun k _ => Nat.zero_le (r.2 k)) (Finset.mem_univ j))
  rw [Finset.sum_comm] at hcard
  calc
    (A.card : ℝ) ≤ ((∑ j, ∑ r ∈ A, r.2 j : ℕ) : ℝ) := by
      exact_mod_cast hcard
    _ = ∑ j, ((∑ r ∈ A, r.2 j : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
    _ ≤ ∑ j, B j := Finset.sum_le_sum (fun j _ => hB j)

/-- The tagged union pays exactly the sum of the two input masses,
even when the two input dictionaries have common records. -/
theorem paired_input_mass {I J : Type*} [Fintype J]
    (A B : Finset (ProfiledRecord I J)) (L : J → ℝ) :
    letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
    (∑ r ∈ A.disjSum B, Real.exp (-layerCost L (pairedBandProfile r))) =
      (∑ r ∈ A, Real.exp (-layerCost L r.2)) +
        ∑ r ∈ B, Real.exp (-layerCost L r.2) := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion]
  rw [Finset.sum_map, Finset.sum_map]
  rfl

/-- One paired decoding step preserves a unit rooted mass at doubled
profile cost. The precise logarithmic price of the parent/address
choices is paid by each nonzero input profile. -/
theorem paired_rooted_dictionary_mass {I J : Type*} [Fintype I] [Fintype J]
    (F G : I → Finset (ProfiledRecord I J)) (f : ℝ → ℝ)
    (K D : ℕ) (L : J → ℝ)
    (hF : ∀ i, ∑ r ∈ F i, Real.exp (-layerCost L r.2) ≤ 1)
    (hG : ∀ i, ∑ r ∈ G i, Real.exp (-layerCost L r.2) ≤ 1)
    (hnF : ∀ i, ∀ r ∈ F i, r.2 ≠ 0)
    (hnG : ∀ i, ∀ r ∈ G i, r.2 ≠ 0)
    (hL : ∀ j, Real.log (2*(1+(K : ℝ)*((D : ℝ)+1))) ≤ L j)
    (i : I) :
    ∑ r ∈ pairedRootedDictionary F G f K D i,
      Real.exp (-layerCost (2 • L) r.2) ≤ 1 := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  let H := fun j => (F j).disjSum (G j)
  let C : ℝ := 2*(1+(K : ℝ)*((D : ℝ)+1))
  have hC : 1 ≤ C := by
    unfold C
    nlinarith only [show 0 ≤ (K : ℝ)*((D : ℝ)+1) by positivity]
  have hm : ∀ j, ∑ r ∈ H j, Real.exp (-layerCost L (pairedBandProfile r)) ≤ 2 := by
    intro j
    change (∑ r ∈ (F j).disjSum (G j),
      Real.exp (-layerCost L (pairedBandProfile r))) ≤ 2
    rw [paired_input_mass]
    linarith only [hF j,hG j]
  have hn : ∀ j, ∀ r ∈ H j, pairedBandProfile r ≠ 0 := by
    intro j r hr
    cases r with
    | inl r =>
      have h : r ∈ F j := by simpa [H] using hr
      exact hnF j r h
    | inr r =>
      have h : r ∈ G j := by simpa [H] using hr
      exact hnG j r h
  have hc : ∀ j, ∀ r ∈ H j,
      2*(1+(K : ℝ)*(D+1)) ≤ Real.exp (layerCost L (pairedBandProfile r)) := by
    intro j r hr
    have hl := nonzero_layer_cost_lower L (pairedBandProfile r) (Real.log C)
      (Real.log_nonneg hC) hL (hn j r hr)
    have he := Real.exp_le_exp.mpr hl
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hC)] at he
    exact he
  unfold pairedRootedDictionary
  exact decoded_layer_mass (pairedBandSupport f) H K D
    (pairedBandValue f) pairedBandProfile 0 L hm hc i

#print axioms profiled_record_card_le
#print axioms paired_input_mass
#print axioms paired_rooted_dictionary_mass

end PTGraphs

