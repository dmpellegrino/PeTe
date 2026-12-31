import CyclicBH_V10
import BleiFinnerV11

/-! Integration of the exact Bernstein and Potts estimates into the
same splitMatrix used by V07. -/
namespace CyclicBH
open Finset Filter Topology

/-- Exact combined row estimate. The binomial factor here already includes
the orbit normalization and mixed polarization: no extra binomial factor
is introduced. Only sharp real Potts HC is a hypothesis. -/
theorem mixedStepSharp {I : Type} [Fintype I] {n d m q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hmd : m ≤ d)
    (hc : RealPottsHC q n (2*(m:ℝ)/(m+1))
      ((2*(m:ℝ)/(m+1)-1)^(gammaPotts q)))
    (B : ℝ) (hB : 0 < B) (ih : BH (cyc q) n m B)
    (u : I → Fin n → ZMod q) (hd : ∀ i, (supp (u i)).card ≤ d)
    (a : I → ℂ) (M : ℝ) (hM : 0 < M)
    (hf : ∀ z : Fin n → ZMod q, ‖∑ i, a i * ∏ j, cyc q (u i j) (z j)‖ ≤ M) :
    ∑ r, (∑ s, ‖splitMatrix d m u a r s‖^2)^((m:ℝ)/(m+1)) ≤
      ((((m:ℝ)+1)/(m-1))^(gammaPotts q*((d-m:ℕ):ℝ)) *
        (Nat.choose (2*d) (2*m):ℝ) * B * M) ^ (2*(m:ℝ)/(m+1)) := by
  let C := splitMatrix d m u a
  let g := fun r (y : Fin n → ZMod q) => ∑ s, C r s * ∏ j, cyc q (s j) (y j)
  let P := (Nat.choose (2*d) (2*m):ℝ)*M
  let p := 2*(m:ℝ)/(m+1)
  let K := (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d-m:ℕ):ℝ))
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < p := by unfold p; positivity
  have hK : 0 ≤ K := Real.rpow_nonneg (div_nonneg (by positivity) (by linarith)) _
  have hchoose : 0 < (Nat.choose (2*d) (2*m):ℝ) := by
    exact_mod_cast (Nat.choose_pos (show 2*m ≤ 2*d by omega))
  have hP : 0 < P := by unfold P; positivity
  have H (y : Fin n → ZMod q) : ∑ r, ‖g r y‖^p ≤ (B*P)^p := by
    refine ih (fun r => g r y) ?_ P hP ?_
    · intro r hr
      by_contra hbad
      apply hr
      apply sum_eq_zero
      intro s _
      have h0 : C r s = 0 := by
        by_contra hh
        exact hbad (splitDegree d m u a hd r s hh).1
      rw [h0,zero_mul]
    · intro x
      unfold g C
      rw [splitPolar d m u a (cyc q) (cyc_zero q) x y]
      refine polarBoundExact _ _ _ _ hd ?_ M hM.le hf x y m hmd
      intro i j hj
      have h0 : u i j = 0 := by simpa [supp] using hj
      simp [h0,cyc_zero]
  have hrows (r s : Fin n → ZMod q) :
      fourier (cyc q) (g r) s ≠ 0 → (supp s).card ≤ d-m := by
    intro hne
    have he : fourier (cyc q) (g r) s = C r s := by
      dsimp [g]
      rw [cyclicFourierSynthesis]
    rw [he] at hne
    exact (splitDegree d m u a hd r s hne).2
  have E := sharpPottsBlock q n d m hq hm hc C g
    (fun r => modeEnergy (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q) (C r))
    hrows (B*P) (by positivity) H
  have E' := Real.rpow_le_rpow (Real.rpow_nonneg
      (sum_nonneg fun _ _ => Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _) _) E hp.le
  change ((∑ r, (∑ s, ‖C r s‖^2)^((m:ℝ)/(m+1)))^(1/p))^p ≤ (K*(B*P))^p at E'
  rw [← Real.rpow_mul (sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _),
    div_mul_cancel₀ _ hp.ne',Real.rpow_one] at E'
  convert E' using 1
  congr 1
  unfold K P
  ring

/-- A sorted finite array with repetitions allowed only at a maximal dummy
symbol is determined by its non-dummy range. This is the sorting fact used
when compressing the rows of the overlapping Blei array. -/
theorem sortedDummy_unique {J A : Type} [Fintype J] [LinearOrder J] [LinearOrder A]
    (z : A) (f g : J → A) (hf : Monotone f) (hg : Monotone g)
    (hfmax : ∀ j, f j ≤ z) (hgmax : ∀ j, g j ≤ z)
    (hfi : ∀ i j, f i ≠ z → f i = f j → i = j)
    (hgi : ∀ i j, g i ≠ z → g i = g j → i = j)
    (hfg : ∀ a, a ≠ z → ((∃ j, f j = a) ↔ ∃ j, g j = a)) : f = g := by
  classical
  have hle (F G : J → A) (hF : Monotone F) (hG : Monotone G)
      (hGmax : ∀ j, G j ≤ z)
      (hFi : ∀ i j, F i ≠ z → F i = F j → i = j)
      (hFG : ∀ a, a ≠ z → (∃ j, F j = a) → ∃ j, G j = a) :
      ∀ j, G j ≤ F j := by
    intro j
    by_contra! hj
    let L := univ.filter fun i : J => i ≤ j
    let R := univ.filter fun i : J => i < j
    have hlt (i : L) : F i.val < z :=
      (lt_of_le_of_lt (hF (mem_filter.mp i.property).2) hj).trans_le (hGmax j)
    have hex (i : L) : ∃ k : J, G k = F i.val :=
      hFG (F i.val) (hlt i).ne ⟨i.val,rfl⟩
    choose k hk using hex
    have hkj (i : L) : k i < j := by
      by_contra! h
      have hle := hG h
      rw [hk i] at hle
      exact (not_lt_of_ge hle) ((hF (mem_filter.mp i.property).2).trans_lt hj)
    let e : L → R := fun i => ⟨k i,mem_filter.mpr ⟨mem_univ _,hkj i⟩⟩
    have hinj : Function.Injective e := by
      intro i i' he
      have hk' : k i = k i' := congrArg Subtype.val he
      apply Subtype.ext
      exact hFi _ _ (hlt i).ne ((hk i).symm.trans ((congrArg G hk').trans (hk i')))
    have hcard := Fintype.card_le_of_injective e hinj
    simp only [Fintype.card_coe] at hcard
    have hLR : L = insert j R := by
      ext i
      simp only [L,R,mem_filter,mem_univ,true_and,mem_insert]
      exact le_iff_eq_or_lt
    rw [hLR,card_insert_of_notMem (by simp [R])] at hcard
    omega
  funext j
  exact le_antisymm (hle g f hg hf hfmax hgi (fun a ha => (hfg a ha).mpr) j)
    (hle f g hf hg hgmax hfi (fun a ha => (hfg a ha).mp) j)

section CanonicalSlots
variable {K : Type} [Zero K] [DecidableEq K] {n d : ℕ}

noncomputable def slotSymbol (u : Fin n → K) (j : Fin d) : Option (Fin n × K) :=
  if h : j.val < (supp u).card then
    some ((((supp u).orderIsoOfFin rfl) ⟨j.val,h⟩).val,
      u (((supp u).orderIsoOfFin rfl) ⟨j.val,h⟩).val)
  else none

def symbolCoord : Option (Fin n × K) → Fin (n+1)
  | none => Fin.last n
  | some (i,_) => i.castSucc

noncomputable def slotCoord (u : Fin n → K) (j : Fin d) : Fin (n+1) :=
  symbolCoord (slotSymbol u j)

theorem slotCoord_monotone (u : Fin n → K) : Monotone (slotCoord (d := d) u) := by
  intro i j hij
  unfold slotCoord slotSymbol
  by_cases h : j.val < (supp u).card
  · have hi : i.val < (supp u).card := lt_of_le_of_lt hij h
    rw [dif_pos hi,dif_pos h]
    change (((supp u).orderIsoOfFin rfl) ⟨i.val,hi⟩).val.val ≤
      (((supp u).orderIsoOfFin rfl) ⟨j.val,h⟩).val.val
    exact ((supp u).orderIsoOfFin rfl).monotone hij
  · rw [dif_neg h]
    split_ifs <;> exact Fin.le_last _

theorem slotCoord_nondummy_injective (u : Fin n → K) (i j : Fin d)
    (hi : slotCoord u i ≠ Fin.last n) (he : slotCoord u i = slotCoord u j) :
    i = j := by
  unfold slotCoord slotSymbol at *
  split_ifs at he with h1 h2 h2
  · rw [dif_pos h1] at hi
    change (((supp u).orderIsoOfFin rfl) ⟨i.val,h1⟩).val.castSucc =
      (((supp u).orderIsoOfFin rfl) ⟨j.val,h2⟩).val.castSucc at he
    have h := Fin.castSucc_injective _ he
    have h' := ((supp u).orderIsoOfFin rfl).injective (Subtype.ext h)
    exact Fin.ext (congrArg (fun x : Fin (supp u).card => x.val) h')
  · exact (hi (by rwa [dif_pos h1])).elim
  · rw [dif_neg h1] at hi
    exact (hi rfl).elim
  · rw [dif_neg h1] at hi
    exact (hi rfl).elim

/-- Exactly those coordinates appearing in a specified block of the
canonical padded support. -/
noncomputable def blockCoords (u : Fin n → K) (S : Finset (Fin d)) : Finset (Fin n) :=
  (supp u).filter fun k => ∃ j ∈ S, slotSymbol u j = some (k,u k)

theorem blockCoords_subset (u : Fin n → K) (S : Finset (Fin d)) :
    blockCoords u S ⊆ supp u := filter_subset _ _

theorem slotSymbol_some (u : Fin n → K) (j : Fin d) (k : Fin n) (a : K)
    (h : slotSymbol u j = some (k,a)) : k ∈ supp u ∧ a = u k := by
  unfold slotSymbol at h
  split_ifs at h with hj
  have he := Option.some.inj h
  have he1 : (((supp u).orderIsoOfFin rfl) ⟨j.val,hj⟩).val = k := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  refine ⟨?_ , ?_⟩
  · rw [← he1]
    exact (((supp u).orderIsoOfFin rfl) ⟨j.val,hj⟩).property
  · exact he2.symm.trans (congrArg u he1)

theorem slotSymbol_exists (u : Fin n → K) (hd : (supp u).card ≤ d)
    (k : Fin n) (hk : k ∈ supp u) :
    ∃ j : Fin d, slotSymbol u j = some (k,u k) := by
  let j := ((supp u).orderIsoOfFin rfl).symm ⟨k,hk⟩
  have hj : j.val < d := j.isLt.trans_le hd
  refine ⟨⟨j.val,hj⟩,?_⟩
  unfold slotSymbol
  rw [dif_pos j.isLt]
  change some ((((supp u).orderIsoOfFin rfl) j).val,u (((supp u).orderIsoOfFin rfl) j).val) = _
  rw [show ((supp u).orderIsoOfFin rfl) j = ⟨k,hk⟩ from
    ((supp u).orderIsoOfFin rfl).apply_symm_apply _]

theorem blockCoords_card_le (u : Fin n → K) (S : Finset (Fin d)) :
    (blockCoords u S).card ≤ S.card := by
  classical
  let A := blockCoords u S
  have hex (k : A) : ∃ j ∈ S, slotSymbol u j = some (k.val,u k.val) :=
    (mem_filter.mp k.property).2
  choose j hj hs using hex
  let f : A → S := fun k => ⟨j k,hj k⟩
  have hf : Function.Injective f := by
    intro k l h
    have he : j k = j l := congrArg Subtype.val h
    have h' := (hs k).symm.trans ((congrArg (slotSymbol u) he).trans (hs l))
    exact Subtype.ext (congrArg Prod.fst (Option.some.inj h'))
  simpa using Fintype.card_le_of_injective f hf

theorem blockCoords_complement (u : Fin n → K) (hd : (supp u).card ≤ d)
    (S : Finset (Fin d)) : blockCoords u Sᶜ = supp u \ blockCoords u S := by
  classical
  ext k
  rw [Finset.mem_sdiff]
  constructor
  · intro hk
    obtain ⟨hks,j,hj,he⟩ := mem_filter.mp hk
    refine ⟨hks,?_⟩
    rintro h
    obtain ⟨_,i,hi,hs⟩ := mem_filter.mp h
    have hco : slotCoord u j = slotCoord u i := by simp [slotCoord,he,hs]
    have hne : slotCoord u j ≠ Fin.last n := by
      rw [slotCoord,he]
      exact Fin.castSucc_ne_last _
    have hji := slotCoord_nondummy_injective u j i hne hco
    exact (mem_compl.mp hj) (hji.symm ▸ hi)
  · intro hk
    obtain ⟨j,he⟩ := slotSymbol_exists u hd k hk.1
    refine mem_filter.mpr ⟨hk.1,j,mem_compl.mpr ?_,he⟩
    intro hj
    exact hk.2 (mem_filter.mpr ⟨hk.1,j,hj,he⟩)

theorem slotCoord_range_block (u : Fin n → K) (S : Finset (Fin d)) (r : Fin (n+1))
    (hr : r ≠ Fin.last n) :
    (∃ i : S, slotCoord u i.val = r) ↔
      ∃ k ∈ blockCoords u S, k.castSucc = r := by
  constructor
  · rintro ⟨i,hi⟩
    cases hs : slotSymbol u i.val with
    | none =>
      have he : slotCoord u i.val = Fin.last n := by simp [slotCoord,hs,symbolCoord]
      exact (hr (hi.symm.trans he)).elim
    | some a =>
      obtain ⟨hk,ha⟩ := slotSymbol_some u i.val a.1 a.2 (by simpa using hs)
      refine ⟨a.1,mem_filter.mpr ⟨hk,i.val,i.property,?_⟩,?_⟩
      · simpa only [← ha,Prod.mk.eta] using hs
      · simpa [slotCoord,hs,symbolCoord] using hi
  · rintro ⟨k,hk,he⟩
    obtain ⟨_,i,hi,hs⟩ := mem_filter.mp hk
    exact ⟨⟨i,hi⟩,by simp [slotCoord,hs,symbolCoord,he]⟩

theorem slotProjection_eq_of_cut_eq (u v : Fin n → K) (S : Finset (Fin d))
    (h : cut u (blockCoords u S) = cut v (blockCoords v S)) :
    (fun j : S => slotSymbol u j.val) = fun j : S => slotSymbol v j.val := by
  have hA : blockCoords u S = blockCoords v S := by
    rw [← supp_cut _ _ (blockCoords_subset u S), ← supp_cut _ _ (blockCoords_subset v S),h]
  let f : S → Fin (n+1) := fun j => slotCoord u j.val
  let g : S → Fin (n+1) := fun j => slotCoord v j.val
  have hfg : f = g := sortedDummy_unique (Fin.last n) f g
    (fun i j hij => slotCoord_monotone u hij) (fun i j hij => slotCoord_monotone v hij)
    (fun _ => Fin.le_last _) (fun _ => Fin.le_last _)
    (fun i j hi he => Subtype.ext (slotCoord_nondummy_injective u i.val j.val hi he))
    (fun i j hi he => Subtype.ext (slotCoord_nondummy_injective v i.val j.val hi he)) (by
      intro r hr
      change (∃ j : S, slotCoord u j.val = r) ↔ ∃ j : S, slotCoord v j.val = r
      rw [slotCoord_range_block u S r hr,slotCoord_range_block v S r hr,hA])
  funext j
  have hc := congrFun hfg j
  change slotCoord u j.val = slotCoord v j.val at hc
  cases hu : slotSymbol u j.val with
  | none =>
    cases hv : slotSymbol v j.val with
    | none => rfl
    | some b =>
      simp [slotCoord,hu,hv,symbolCoord] at hc
      exact (Fin.castSucc_ne_last b.1 hc.symm).elim
  | some a =>
    cases hv : slotSymbol v j.val with
    | none =>
      simp [slotCoord,hu,hv,symbolCoord] at hc
    | some b =>
      have hco : a.1 = b.1 := Fin.castSucc_injective _ (by simpa [slotCoord,hu,hv,symbolCoord] using hc)
      obtain ⟨hau,ha⟩ := slotSymbol_some u j.val a.1 a.2 (by simpa using hu)
      obtain ⟨hbv,hb⟩ := slotSymbol_some v j.val b.1 b.2 (by simpa using hv)
      have hmemu : a.1 ∈ blockCoords u S :=
        mem_filter.mpr ⟨hau,j.val,j.property,by simpa only [← ha,Prod.mk.eta] using hu⟩
      have hmemv : a.1 ∈ blockCoords v S := hA ▸ hmemu
      have hab : u a.1 = v a.1 := by
        simpa [cut,hmemu,hmemv] using congrFun h a.1
      exact congrArg some (Prod.ext hco (by rw [ha,hb,← hco,hab]))

/-- Decode any projected slot tuple. For canonical tuples this is exactly
the Fourier index cut down to the coordinates represented in the block. -/
noncomputable def decodeBlock (S : Finset (Fin d)) (x : S → Option (Fin n × K))
    (k : Fin n) : K :=
  open Classical in
  if h : ∃ j : S, ∃ a : K, x j = some (k,a) then
    Classical.choose (Classical.choose_spec h)
  else 0

theorem decodeBlock_slotSymbol (u : Fin n → K) (S : Finset (Fin d)) :
    decodeBlock S (fun j => slotSymbol u j.val) = cut u (blockCoords u S) := by
  classical
  funext k
  unfold decodeBlock cut
  split_ifs with h hA hA
  · exact (slotSymbol_some u (Classical.choose h).val k _
      (Classical.choose_spec (Classical.choose_spec h))).2
  · obtain ⟨hk,ha⟩ := slotSymbol_some u (Classical.choose h).val k _
      (Classical.choose_spec (Classical.choose_spec h))
    exact False.elim (hA (mem_filter.mpr ⟨hk, (Classical.choose h).val,
      (Classical.choose h).property, ha ▸ Classical.choose_spec (Classical.choose_spec h)⟩))
  · obtain ⟨_,j,hj,he⟩ := mem_filter.mp hA
    exact False.elim (h ⟨⟨j,hj⟩,u k,he⟩)
  · rfl

theorem blockCoords_univ (u : Fin n → K) (hd : (supp u).card ≤ d) :
    blockCoords u (univ : Finset (Fin d)) = supp u := by
  ext k
  constructor
  · exact fun h => blockCoords_subset u _ h
  · intro hk
    obtain ⟨j,hj⟩ := slotSymbol_exists u hd k hk
    exact mem_filter.mpr ⟨hk,j,mem_univ _,hj⟩

theorem cut_supp_identity (u : Fin n → K) : cut u (supp u) = u := by
  funext k
  by_cases hk : u k = 0 <;> simp [cut,supp,hk]

theorem slotSymbol_injective_on_supportBound {I : Type} (u : I → Fin n → K)
    (hu : Function.Injective u) (hd : ∀ i, (supp (u i)).card ≤ d) :
    Function.Injective (fun i : I => slotSymbol (d:=d) (u i)) := by
  intro i j he
  apply hu
  have h := congrArg (fun F : Fin d → Option (Fin n × K) =>
      decodeBlock (univ : Finset (Fin d)) (fun z => F z.val)) he
  simp_rw [decodeBlock_slotSymbol,blockCoords_univ _ (hd _),cut_supp_identity] at h
  exact h

end CanonicalSlots

/-- Compress both block coordinates into actual Fourier frequencies.
Injectivity is required only on the nonzero rows and within their fibers. -/
theorem mixedRowCompression {Y X A B : Type} [Fintype Y] [Fintype X]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq A] [DecidableEq B]
    (proj : Y → X) (b : Y → ℝ) (hb : ∀ y, 0 ≤ b y)
    (rkey : X → A) (ckey : Y → B) (C : A → B → ℂ)
    (hr : Set.InjOn rkey {x | row proj b x ≠ 0})
    (hc : ∀ x, Set.InjOn ckey {y | proj y = x ∧ b y ≠ 0})
    (he : ∀ y, b y ≤ ‖C (rkey (proj y)) (ckey y)‖)
    (p : ℝ) (hp : 0 < p) :
    ∑ x, row proj b x ^ p ≤ ∑ r, (∑ s, ‖C r s‖^2)^p := by
  classical
  have hrow (x : X) : row proj b x ≤ ∑ j, ‖C (rkey x) j‖^2 := by
    let s := univ.filter (fun y : Y => proj y = x ∧ b y ≠ 0)
    have hs (y : Y) : y ∈ s ↔ proj y = x ∧ b y ≠ 0 := by simp [s]
    have hk := (hc x).mono (fun y hy => (hs y).mp hy)
    calc
      _ = ∑ y ∈ s, b y ^ 2 := by
        unfold row
        rw [← sum_filter]
        symm
        apply sum_subset
        · intro y hy
          exact mem_filter.mpr ⟨mem_univ _, ((hs y).mp hy).1⟩
        · intro y hy hny
          have hz : b y = 0 := by
            by_contra h
            exact hny ((hs y).mpr ⟨(mem_filter.mp hy).2,h⟩)
          simp [hz]
      _ ≤ ∑ j ∈ s.image ckey, ‖C (rkey x) j‖ ^ 2 := by
        rw [sum_image hk]
        apply sum_le_sum
        intro y hy
        rw [← ((hs y).mp hy).1]
        exact pow_le_pow_left₀ (hb y) (he y) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)
  let ss := univ.filter (fun x => row proj b x ≠ 0)
  have hss (x : X) : x ∈ ss ↔ row proj b x ≠ 0 := by simp [ss]
  calc
    _ = ∑ x ∈ ss, row proj b x ^ p := by
      symm
      apply sum_subset (subset_univ _)
      intro x _ hx
      have hz : row proj b x = 0 := by by_contra hh; exact hx ((hss x).mpr hh)
      simp [hz,Real.zero_rpow hp.ne']
    _ ≤ ∑ r ∈ ss.image rkey, (∑ j, ‖C r j‖^2)^p := by
      rw [sum_image (hr.mono (fun x hx => (hss x).mp hx))]
      exact sum_le_sum (fun x _ => Real.rpow_le_rpow (row_nonneg _ _ _) (hrow x) hp.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _)

/-- Nonzero row of the projected array contains a nonzero tuple. -/
lemma row_ne_zero_has_tuple {Y X : Type} [Fintype Y] [DecidableEq X]
    (proj : Y → X) (b : Y → ℝ) (x : X) (h : row proj b x ≠ 0) :
    ∃ y, proj y = x ∧ b y ≠ 0 := by
  classical
  by_contra! hn
  apply h
  unfold row
  apply sum_eq_zero
  intro y _
  split_ifs with he
  · simp [hn y he]
  · rfl

/-- Exact canonical support packing for all size-m subsets. Overlapping
Blei and mixed-row compression give the precise unnormalized inequality. -/
theorem packBoundSharp {K I : Type} [Fintype K] [Zero K] [DecidableEq K]
    [Fintype I] {n d m : ℕ}
    (hm : 0 < m) (hmd : m ≤ d)
    (u : I → Fin n → K) (hu : Function.Injective u)
    (hd : ∀ i, (supp (u i)).card ≤ d) (a : I → ℂ)
    (M : ℝ) (hM : 0 < M)
    (h : ∑ p, (∑ r, ‖splitMatrix d m u a p r‖^2)^((m:ℝ)/(m+1)) ≤
      M^(2*(m:ℝ)/(m+1))) :
    ∑ i, ‖a i‖^(2*(d:ℝ)/(d+1)) ≤ M^(2*(d:ℝ)/(d+1)) := by
  classical
  let encode := fun i : I => slotSymbol (d:=d) (u i)
  have hinj : Function.Injective encode := slotSymbol_injective_on_supportBound u hu hd
  let b := Function.extend encode (fun i => ‖a i‖) (fun _ => (0:ℝ))
  have hout (y) (hy : y ∉ Set.range encode) : b y = 0 :=
    Function.extend_apply' _ _ _ hy
  have henc (i) : b (encode i) = ‖a i‖ := hinj.extend_apply _ _ i
  have hnonneg (y) : 0 ≤ b y := by
    by_cases hy : y ∈ Set.range encode
    · obtain ⟨i,rfl⟩ := hy
      rw [henc]
      exact norm_nonneg _
    · exact (hout y hy).ge
  have hd0 := hm.trans_le hmd
  rw [← compressedSum b encode hinj a hout henc _ (by positivity)]
  refine uniformBlockBlei hm hmd b hnonneg M hM ?_
  intro S hS
  let proj := fun y : Fin d → Option (Fin n × K) => fun j : S => y j.val
  let rkey := decodeBlock (K:=K) (n:=n) S
  let ckey := fun y : Fin d → Option (Fin n × K) =>
    decodeBlock Sᶜ (fun j => y j.val)
  let C := splitMatrix d m u a
  have hr (i : I) : rkey (proj (encode i)) = cut (u i) (blockCoords (u i) S) :=
    decodeBlock_slotSymbol _ _
  have hc (i : I) : ckey (encode i) = cut (u i) (supp (u i) \ blockCoords (u i) S) := by
    unfold ckey encode
    rw [decodeBlock_slotSymbol,blockCoords_complement _ (hd i)]
  have hrow : Set.InjOn rkey {x | row proj b x ≠ 0} := by
    intro x hx x' hx' he
    obtain ⟨y,hy,hb⟩ := row_ne_zero_has_tuple proj b x hx
    obtain ⟨y',hy',hb'⟩ := row_ne_zero_has_tuple proj b x' hx'
    obtain ⟨i,rfl⟩ := (show y ∈ Set.range encode from by_contra fun hn => hb (hout y hn))
    obtain ⟨j,rfl⟩ := (show y' ∈ Set.range encode from by_contra fun hn => hb' (hout y' hn))
    rw [← hy,← hy',hr,hr] at he
    rw [← hy,← hy']
    exact slotProjection_eq_of_cut_eq (u i) (u j) S he
  have hcol (x : S → Option (Fin n × K)) : Set.InjOn ckey {y | proj y = x ∧ b y ≠ 0} := by
    intro y hy z hz he
    obtain ⟨i,rfl⟩ := (show y ∈ Set.range encode from by_contra fun hn => hy.2 (hout y hn))
    obtain ⟨j,rfl⟩ := (show z ∈ Set.range encode from by_contra fun hn => hz.2 (hout z hn))
    have hrr := congrArg rkey (hy.1.trans hz.1.symm)
    rw [hr,hr] at hrr
    rw [hc,hc] at he
    exact congrArg encode (hu (split_unique _ _ _ _ (blockCoords_subset _ _)
      (blockCoords_subset _ _) hrr he).1)
  have hdom (y) : b y ≤ ‖C (rkey (proj y)) (ckey y)‖ := by
    by_cases hy : y ∈ Set.range encode
    · obtain ⟨i,rfl⟩ := hy
      rw [henc,hr,hc]
      apply splitDominates d m u hu a i _ (blockCoords_subset _ _)
      · exact (blockCoords_card_le _ S).trans_eq hS
      · rw [← blockCoords_complement _ (hd i)]
        exact (blockCoords_card_le _ Sᶜ).trans (by rw [card_compl,Fintype.card_fin,hS])
      · exact hmd
    · rw [hout y hy]
      exact norm_nonneg _
  exact (mixedRowCompression proj b hnonneg rkey ckey C hrow hcol hdom
    ((m:ℝ)/(m+1)) (by positivity)).trans h

/-- Sharp recurrence for finite-dimensional admissibility, conditional
solely on the classical sharp real Potts HC at p_m. -/
theorem recurrenceSharp (q n d m : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hm : 2 ≤ m) (hmd : m ≤ d)
    (hc : RealPottsHC q n (2*(m:ℝ)/(m+1))
      ((2*(m:ℝ)/(m+1)-1)^(gammaPotts q)))
    (B : ℝ) (hB : 0 < B) (ih : BH (cyc q) n m B) :
    BH (cyc q) n d
      (B*(((m:ℝ)+1)/(m-1))^(gammaPotts q*((d-m:ℕ):ℝ)) *
        (Nat.choose (2*d) (2*m):ℝ)) := by
  classical
  intro a hs M hM hf
  let P := fun r => a r ≠ 0
  let u : Subtype P → Fin n → ZMod q := Subtype.val
  let K := (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d-m:ℕ):ℝ))
  let L := (Nat.choose (2*d) (2*m):ℝ)
  let D := K*L*B*M
  have hu : Function.Injective u := Subtype.val_injective
  have hdeg : ∀ i, (supp (u i)).card ≤ d := fun i => hs _ i.property
  have hF (z : Fin n → ZMod q) : ‖∑ i, a (u i) * ∏ j, cyc q (u i j) (z j)‖ ≤ M := by
    have H := hf z
    rw [← Fintype.sum_subtype_add_sum_subtype P,
      sum_eq_zero (s := (univ : Finset {r // ¬ P r})),add_zero] at H
    · exact H
    · intro i _
      rw [show a i.val = 0 from not_ne_iff.mp i.property,zero_mul]
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos (by positivity) (by linarith)) _
  have hL : 0 < L := by
    unfold L; exact_mod_cast (Nat.choose_pos (show 2*m ≤ 2*d by omega))
  have hD : 0 < D := by unfold D; positivity
  have H := packBoundSharp (show 0 < m by omega) hmd u hu hdeg (fun i => a (u i))
      D hD (mixedStepSharp hq hm hmd hc B hB ih u hdeg _ M hM hF)
  rw [← Fintype.sum_subtype_add_sum_subtype P,
    sum_eq_zero (s := (univ : Finset {r // ¬ P r})),add_zero]
  · change ∑ i, ‖a (u i)‖^(2*(d:ℝ)/(d+1)) ≤ (B*K*L*M)^(2*(d:ℝ)/(d+1))
    convert H using 2
    unfold D
    ring
  · intro i _
    rw [show a i.val = 0 from not_ne_iff.mp i.property,norm_zero,
      Real.zero_rpow (by
        have hdp : 0 < d := by omega
        positivity)]

/-- The precise Proposition 4.3 of Pellegrino--Raposo, conditional only on
the sharp real Potts HC inequality in all finite dimensions. The statement
uses natural m and d with 2≤m≤d, hence includes the published range. -/
theorem optimalUniformBH_recurrenceSharp (q d m : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hm : 2 ≤ m) (hmd : m ≤ d)
    (hc : ∀ n, RealPottsHC q n (2*(m:ℝ)/(m+1))
      ((2*(m:ℝ)/(m+1)-1)^(gammaPotts q))) :
    optimalUniformBH q d ≤ optimalUniformBH q m *
       (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d:ℝ)-m)) *
       (Nat.choose (2*d) (2*m):ℝ) := by
  have hm0 : 0 < m := by omega
  have hd0 : 0 < d := by omega
  have hB := zero_lt_one.trans_le (optimalUniformBH_bounds q hm0).1
  have badm := optimalUniformBH_admissible q hm0
  have hK : 0 < (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d-m:ℕ):ℝ)) :=
    Real.rpow_pos_of_pos (div_pos (by positivity) (by
      linarith [(show (2:ℝ) ≤ m by exact_mod_cast hm)])) _
  have hL : 0 < (Nat.choose (2*d) (2*m):ℝ) := by
    exact_mod_cast (Nat.choose_pos (show 2*m ≤ 2*d by omega))
  have hmem : (optimalUniformBH q m * (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d-m:ℕ):ℝ)) *
      (Nat.choose (2*d) (2*m):ℝ)) ∈ admissibleUniformBH q d :=
    ⟨by positivity,fun n => recurrenceSharp q n d m hq hm hmd (hc n) _ hB (badm.2 n)⟩
  have H := csInf_le ⟨1,fun _ hx => admissibleUniformBH_ge_one q hd0 hx⟩ hmem
  rwa [Nat.cast_sub hmd] at H

/-- Theorem A reduced to the classical sharp real Potts hypercontractivity
at the BH exponents p_m. The exact recurrence, overlapping Blei,
polarization, and all asymptotic estimates are now unconditional proofs. -/
theorem optimalUniformBH_sharp_from_PottsHC (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hc : ∀ n m : ℕ, 2 ≤ m → RealPottsHC q n (2*(m:ℝ)/(m+1))
      ((2*(m:ℝ)/(m+1)-1)^(gammaPotts q))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in Filter.atTop,
      optimalUniformBH q d ≤ Real.exp
       (2*Real.sqrt (2*gammaPotts q)*Real.sqrt (d*Real.log d) +
        K*Real.sqrt (d/Real.log d)*Real.log (Real.log d)) :=
  optimalUniformBH_sharp_from_recurrence q hq (fun d m hm hmd =>
    optimalUniformBH_recurrenceSharp q d m hq hm (by omega) (fun n => hc n m hm))

end CyclicBH
#print axioms CyclicBH.mixedStepSharp
#print axioms CyclicBH.sortedDummy_unique
#print axioms CyclicBH.slotCoord_monotone
#print axioms CyclicBH.slotCoord_nondummy_injective
#print axioms CyclicBH.slotSymbol_exists
#print axioms CyclicBH.blockCoords_card_le
#print axioms CyclicBH.blockCoords_complement
#print axioms CyclicBH.slotProjection_eq_of_cut_eq
#print axioms CyclicBH.decodeBlock_slotSymbol
#print axioms CyclicBH.slotSymbol_injective_on_supportBound
#print axioms CyclicBH.mixedRowCompression
#print axioms CyclicBH.packBoundSharp
#print axioms CyclicBH.recurrenceSharp
#print axioms CyclicBH.optimalUniformBH_recurrenceSharp
#print axioms CyclicBH.optimalUniformBH_sharp_from_PottsHC
