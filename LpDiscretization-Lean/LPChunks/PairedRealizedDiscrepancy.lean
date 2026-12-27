import LPChunks.PairedDictionaryColoring
import LPChunks.PairedRecordEnergyIdentity

open scoped BigOperators

namespace PTPairedGrid
open Finset PTGraphs

set_option maxHeartbeats 400000

/-- The merged charge is nonnegative independently of the discard term. -/
theorem pgm_pair_charge_nonneg {n : ℕ} (X Y : Fin n → ℝ) (K D : ℕ)
    (a : ℝ) (j : Fin n) : 0 ≤ pgm_pairCharge X Y K D a j := by
  have h : 1 ≤ 2*(1+(K:ℝ)*((D:ℝ)+1)) := by
    nlinarith only [show 0 ≤ (K:ℝ)*((D:ℝ)+1) by positivity]
  have hb : 0 ≤ pgm_pairBase X Y K D j :=
    (Real.log_nonneg h).trans (le_max_right _ _)
  exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb).trans (le_max_left _ _)

/-- The support envelope and profile budget concern a realized family;
the dictionary, length bounds and address cap are fixed in advance. -/
def pgm_realizedInput {M n : ℕ}
    (F : Fin M → Finset (ProfiledRecord (Fin M) (Fin n)))
    (N : Fin n → ℕ) (D : ℕ) (A : Finset (ProfiledRecord (Fin M) (Fin n))) : Prop :=
  (∀ r ∈ A, r.2 ≠ 0) ∧
  (∀ r ∈ A, ∀ s ∈ A, ∀ i, r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
  (∀ r ∈ A, ∀ i, r.1 i ≠ 0 → r ∈ F i) ∧
  (∀ j, (∑ r ∈ A, r.2 j) ≤ N j) ∧
  (∃ T : Finset (Fin M), T.card ≤ D ∧ ∀ r ∈ A, ∀ i ∉ T, r.1 i = 0)

theorem pgm_realized_pair {M n : ℕ}
    (F G : Fin M → Finset (ProfiledRecord (Fin M) (Fin n)))
    (N P : Fin n → ℕ) (D E : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0)
    (A B : Finset (ProfiledRecord (Fin M) (Fin n)))
    (hA : pgm_realizedInput F N D A) (hB : pgm_realizedInput G P E B) :
    ∃ R : Finset (ProfiledRecord (Fin M) (Fin n)),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i, r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r.1 i) = f (∑ r ∈ A, r.1 i) - f (∑ r ∈ B, r.1 i)) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤ N j+P j) ∧
      (∀ r ∈ R, r.2 ≠ 0) ∧
      (∀ r ∈ R, ∀ i, r.1 i ≠ 0 →
        r ∈ pairedRootedDictionary F G f (∑ j, (N j+P j)) (D+E) i) := by
  classical
  obtain ⟨hnA,hdA,hrA,hpA,T,hT,hTz⟩ := hA
  obtain ⟨hnB,hdB,hrB,hpB,U,hU,hUz⟩ := hB
  have hcA : A.card ≤ ∑ j, N j := by
    have hcast : ∀ j : Fin n, ((∑ r ∈ A, r.2 j : ℕ) : ℝ) ≤ (N j : ℝ) :=
      fun j => Nat.cast_le.mpr (hpA j)
    have h := profiled_record_card_le A (fun j => (N j:ℝ)) hnA hcast
    change (A.card : ℝ) ≤ ∑ j, (N j : ℝ) at h
    rw [← Nat.cast_sum] at h
    exact Nat.cast_le.mp h
  have hcB : B.card ≤ ∑ j, P j := by
    have hcast : ∀ j : Fin n, ((∑ r ∈ B, r.2 j : ℕ) : ℝ) ≤ (P j : ℝ) :=
      fun j => Nat.cast_le.mpr (hpB j)
    have h := profiled_record_card_le B (fun j => (P j:ℝ)) hnB hcast
    change (B.card : ℝ) ≤ ∑ j, (P j : ℝ) at h
    rw [← Nat.cast_sum] at h
    exact Nat.cast_le.mp h
  have hK : A.card+B.card ≤ ∑ j, (N j+P j) := by
    rw [sum_add_distrib]
    exact Nat.add_le_add hcA hcB
  have hD : ∀ a ∈ A.disjSum B, (pairedBandSupport f a).card ≤ D+E := by
    intro a ha
    cases a with
    | inl r =>
      have hr : r ∈ A := by simpa using ha
      have hs : pairedBandSupport f (Sum.inl r) ⊆ T := by
        intro i hi
        apply Classical.byContradiction
        intro hz
        have hn : pairedBandValue f (Sum.inl r) i ≠ 0 := (mem_filter.mp hi).2
        apply hn
        change f (r.1 i) = 0
        rw [hTz r hr i hz,hf]
      exact (card_le_card hs).trans (hT.trans (by omega))
    | inr r =>
      have hr : r ∈ B := by simpa using ha
      have hs : pairedBandSupport f (Sum.inr r) ⊆ U := by
        intro i hi
        apply Classical.byContradiction
        intro hz
        have hn : pairedBandValue f (Sum.inr r) i ≠ 0 := (mem_filter.mp hi).2
        apply hn
        change -f (r.1 i) = 0
        rw [hUz r hr i hz,hf,neg_zero]
      exact (card_le_card hs).trans (hU.trans (by omega))
  obtain ⟨R,hn,hd,he,hp,hno,hr⟩ :=
    paired_rooted_band A B F G f hf (∑ j, (N j+P j)) (D+E)
      hK hD hrA hrB hdA hdB hnA hnB
  exact ⟨R,hn,hd,he,fun j => (hp j).trans (Nat.add_le_add (hpA j) (hpB j)),hno,hr⟩

/-- Sum the squared thresholds by the conserved profile, and apply
Cauchy--Schwarz to the realized records, not to the whole dictionary. -/
theorem pgm_aggregate_paired {M n : ℕ}
    (R : Finset (ProfiledRecord (Fin M) (Fin n)))
    (w : Fin M → ℝ) (N : Fin n → ℕ) (L : Fin n → ℝ)
    (hL : ∀ j, 0 ≤ L j) (hN : ∀ j, (∑ r ∈ R, r.2 j) ≤ N j)
    (hw : ∀ r ∈ R, |∑ i, (w i-1)*r.1 i| ≤
      Real.sqrt (32*∑ j, (r.2 j:ℝ)*L j)*Real.sqrt (∑ i, (r.1 i)^2)) :
    |∑ i, (w i-1)*(∑ r ∈ R, r.1 i)| ≤
      Real.sqrt ((32*∑ j, (N j:ℝ)*L j)*(∑ r ∈ R, ∑ i, (r.1 i)^2)) := by
  classical
  let d := fun r : ProfiledRecord (Fin M) (Fin n) => ∑ i, (w i-1)*r.1 i
  let a := fun r : ProfiledRecord (Fin M) (Fin n) => Real.sqrt (∑ i, (r.1 i)^2)
  let lam := fun r : ProfiledRecord (Fin M) (Fin n) =>
    Real.sqrt (32*∑ j, (r.2 j:ℝ)*L j)
  have hs (r : ProfiledRecord (Fin M) (Fin n)) :
      (lam r)^2 = 32*∑ j, (r.2 j:ℝ)*L j := by
    exact Real.sq_sqrt (mul_nonneg (by norm_num)
      (sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hL j))))
  have ha (r : ProfiledRecord (Fin M) (Fin n)) :
      (a r)^2 = ∑ i, (r.1 i)^2 :=
    Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg (r.1 i)))
  have hb : (∑ r ∈ R, (lam r)^2) ≤ 32*∑ j, (N j:ℝ)*L j := by
    simp_rw [hs]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Finset.sum_comm]
    apply sum_le_sum
    intro j _
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN j) (hL j)
  have he : (∑ r ∈ R, (a r)^2) = ∑ r ∈ R, ∑ i, (r.1 i)^2 := by
    simp_rw [ha]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := R) (f := lam) (g := a)
  have hnon : 0 ≤ ∑ r ∈ R, lam r*a r :=
    sum_nonneg (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hprod : (∑ r ∈ R, lam r*a r)^2 ≤
      (32*∑ j, (N j:ℝ)*L j)*(∑ r ∈ R, ∑ i, (r.1 i)^2) := by
    rw [← he]
    exact hcs.trans (mul_le_mul_of_nonneg_right hb (sum_nonneg (fun r _ => sq_nonneg (a r))))
  have hswap : (∑ i, (w i-1)*(∑ r ∈ R, r.1 i)) = ∑ r ∈ R, d r := by
    simp only [mul_sum,d]
    exact sum_comm
  rw [hswap]
  calc
    _ ≤ ∑ r ∈ R, |d r| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le R d
    _ ≤ ∑ r ∈ R, lam r*a r := sum_le_sum hw
    _ ≤ _ := by
      have h := Real.sqrt_le_sqrt hprod
      rwa [Real.sqrt_sq hnon] at h

/-- One multiplier is chosen before the actual lists. For every pair
of realizations the discrepancy uses the exact energy of the scalar
band difference, with no assumed energy or cardinality of merged records. -/
theorem pgm_realized_grid_discrepancy {C : Type*} [Fintype C]
    {M n : ℕ} (l v : ℕ) (hn : 0 < n)
    (F G : Fin l × Fin v → Fin M → Finset (ProfiledRecord (Fin M) (Fin n)))
    (f : Fin l × Fin v → ℝ → ℝ) (hf : ∀ b, f b 0 = 0)
    (N P : Fin l × Fin v → Fin n → ℕ) (D E : Fin l × Fin v → ℕ)
    (X Y : Fin l × Fin v → Fin n → ℝ)
    (S : Finset (Fin M)) (u : C → Fin M → ℝ)
    (hF : ∀ b i, ∑ r ∈ F b i, Real.exp (-pgm_profileCost (X b) r.2) ≤ 1)
    (hG : ∀ b i, ∑ r ∈ G b i, Real.exp (-pgm_profileCost (Y b) r.2) ≤ 1)
    (hnF : ∀ b i, ∀ r ∈ F b i, r.2 ≠ 0)
    (hnG : ∀ b i, ∀ r ∈ G b i, r.2 ≠ 0)
    (hcost : (Fintype.card C:ℝ) ≤ (M:ℝ)/128)
    (hmask : ((univ \ S).card:ℝ) ≤ (M:ℝ)/128) :
    let K := fun b => ∑ j, (N b j+P b j)
    let Q := fun b => D b+E b
    let L := fun b => pgm_pairCharge (X b) (Y b) (K b) (Q b) (pgm_gridDiscard n b)
    ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
      4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
      (∀ c, (∑ i, w i*u c i) = ∑ i, u c i) ∧
      (∀ i ∉ S, w i = 1) ∧
      ∀ b A B, pgm_realizedInput (F b) (N b) (D b) A →
        pgm_realizedInput (G b) (P b) (E b) B →
        let g := fun i => f b (∑ r ∈ A, r.1 i) - f b (∑ r ∈ B, r.1 i)
        |∑ i, (w i-1)*g i| ≤
          Real.sqrt ((32*∑ j, ((N b j+P b j : ℕ):ℝ)*L b j)*(∑ i, (g i)^2)) := by
  classical
  intro K Q L
  obtain ⟨w,hw,hs,hu,hm,hcol⟩ :=
    pgm_coloring_paired_dictionaries l v hn F G f K Q X Y S u hF hG hnF hnG hcost hmask
  refine ⟨w,hw,hs,hu,hm,?_⟩
  intro b A B hA hB g
  obtain ⟨R,hnR,hd,he,hp,hno,hr⟩ :=
    pgm_realized_pair (F b) (G b) (N b) (P b) (D b) (E b) (f b) (hf b) A B hA hB
  have hg (i : Fin M) : (∑ r ∈ R, r.1 i) = g i := he i
  have htest (r : ProfiledRecord (Fin M) (Fin n)) (h : r ∈ R) :
      |∑ i, (w i-1)*r.1 i| ≤
      Real.sqrt (32*∑ j, (r.2 j:ℝ)*L b j)*Real.sqrt (∑ i, (r.1 i)^2) := by
    obtain ⟨i,hi⟩ := hnR r h
    exact hcol b i r (hr r h i hi) (hno r h)
  have h := pgm_aggregate_paired R w (fun j => N b j+P b j) (L b)
    (fun j => pgm_pair_charge_nonneg (X b) (Y b) (K b) (Q b) (pgm_gridDiscard n b) j) hp htest
  rw [disjoint_record_energy_identity R Prod.fst g hd hg] at h
  simpa only [hg] using h

#print axioms pgm_pair_charge_nonneg
#print axioms pgm_realized_pair
#print axioms pgm_aggregate_paired
#print axioms pgm_realized_grid_discrepancy

end PTPairedGrid

