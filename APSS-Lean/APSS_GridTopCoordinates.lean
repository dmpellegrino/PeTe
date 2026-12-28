import APSS_GridAveragedIncrement

open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Sum of the b largest coordinate moduli, defined without a choice of
ordering or tie-breaking: the largest sum over subsets of size at most b. -/
def gridTopSum {m : ℕ} (b : ℕ) (z : Fin m → ℝ) : ℝ :=
  ↑(((Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ b)).sup
    (fun S => (∑ i ∈ S, |z i|).toNNReal))

theorem gridTopSum_nonneg {m : ℕ} (b : ℕ) (z : Fin m → ℝ) :
    0 ≤ gridTopSum b z := NNReal.coe_nonneg _

theorem sum_abs_le_gridTopSum {m : ℕ} (b : ℕ) (z : Fin m → ℝ)
    (S : Finset (Fin m)) (hS : S.card ≤ b) :
    ∑ i ∈ S, |z i| ≤ gridTopSum b z := by
  unfold gridTopSum
  rw [← Real.toNNReal_le_iff_le_coe]
  exact Finset.le_sup (f := fun T : Finset (Fin m) => (∑ i ∈ T, |z i|).toNNReal)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩)

theorem gridTopSum_attained {m : ℕ} (b : ℕ) (z : Fin m → ℝ) :
    ∃ S : Finset (Fin m), S.card ≤ b ∧ gridTopSum b z = ∑ i ∈ S, |z i| := by
  let T := (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ b)
  have hT : T.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
  obtain ⟨S,hS,he⟩ := Finset.exists_mem_eq_sup T hT
    (fun S => (∑ i ∈ S, |z i|).toNNReal)
  refine ⟨S,(Finset.mem_filter.mp hS).2,?_⟩
  unfold gridTopSum
  change ((T.sup (fun S => (∑ i ∈ S, |z i|).toNNReal) : ℝ≥0):ℝ) = _
  rw [he,Real.coe_toNNReal _ (by positivity)]

theorem gridTopSum_le {m : ℕ} (b : ℕ) (z : Fin m → ℝ) {M : ℝ}
    (hM : ∀ S : Finset (Fin m), S.card ≤ b → ∑ i ∈ S, |z i| ≤ M) :
    gridTopSum b z ≤ M := by
  obtain ⟨S,hS,he⟩ := gridTopSum_attained b z
  exact he ▸ (hM S hS)

theorem gridTopSum_mono {m : ℕ} (b : ℕ) (x y : Fin m → ℝ)
    (h : ∀ i, |x i| ≤ |y i|) : gridTopSum b x ≤ gridTopSum b y :=
  gridTopSum_le b x fun S hS => (Finset.sum_le_sum fun i _ => h i).trans
    (sum_abs_le_gridTopSum b y S hS)

/-- A nonempty coordinate set attains its maximum modulus. -/
theorem absMaxOn_attained {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (z : ι → ℝ) :
    ∃ i ∈ S, absMaxOn S z = |z i| := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup S hS (fun i => (|z i|).toNNReal)
  refine ⟨i,hi,?_⟩
  unfold absMaxOn
  rw [he,Real.coe_toNNReal _ (abs_nonneg _)]

/-- Each partition's block sum selects at most one coordinate per block.
Its value therefore cannot exceed the sum of the b largest moduli. -/
theorem blockMaxSum_le_gridTopSum {m b : ℕ} (π : Fin m → Fin b) (z : Fin m → ℝ) :
    blockMaxSum π z ≤ gridTopSum b z := by
  classical
  let T := (Finset.univ : Finset (Fin b)).filter fun h => (gridBlock π h).Nonempty
  have hsel : ∀ h : T, ∃ i ∈ gridBlock π h.val, absMaxOn (gridBlock π h.val) z = |z i| := by
    intro h
    exact absMaxOn_attained _ (Finset.mem_filter.mp h.property).2 z
  choose f hf hfval using hsel
  have hπ (h : T) : π (f h) = h.val := (Finset.mem_filter.mp (hf h)).2
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact (hπ a).symm.trans ((congrArg π hab).trans (hπ b))
  have hcard : (Finset.univ.image f).card ≤ b := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_coe]
    simpa using Finset.card_le_univ T
  have hT : blockMaxSum π z = ∑ h ∈ T, absMaxOn (gridBlock π h) z := by
    unfold blockMaxSum
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro h _ hn
    have hh : ¬ (gridBlock π h).Nonempty := by
      intro hne
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp hh,absMaxOn_empty]
  rw [hT,← Finset.sum_coe_sort]
  have he : (∑ h : T, absMaxOn (gridBlock π h.val) z) = ∑ i ∈ Finset.univ.image f, |z i| := by
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    exact Finset.sum_congr rfl fun h _ => hfval h
  rw [he]
  exact sum_abs_le_gridTopSum b z _ hcard

theorem gridAverageMax_le_gridTopSum {m b : ℕ} (hb : 0 < b) (z : Fin m → ℝ) :
    gridAverageMax (b := b) z ≤ gridTopSum b z := by
  let κ := Fin m → Fin b
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hK : (Fintype.card κ:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := κ)
  unfold gridAverageMax
  calc
    _ ≤ (Fintype.card κ:ℝ)⁻¹*(∑ _π : κ, gridTopSum b z) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => blockMaxSum_le_gridTopSum π z) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hK,one_mul]

/-- An isolated coordinate in S has a color not shared by any other element
of S. In summing isolated coordinates, no color is counted twice. -/
def gridIsolated {m b : ℕ} (π : Fin m → Fin b) (S : Finset (Fin m)) (i : Fin m) : Prop :=
  ∀ j ∈ S.erase i, π j ≠ π i

noncomputable instance gridIsolatedDecidable {m b : ℕ} (π : Fin m → Fin b) (S : Finset (Fin m)) :
    DecidablePred (gridIsolated π S) := Classical.decPred _

theorem isolated_sum_le_blockMaxSum {m b : ℕ} (π : Fin m → Fin b)
    (S : Finset (Fin m)) (z : Fin m → ℝ) :
    (∑ i ∈ S.filter (gridIsolated π S), |z i|) ≤ blockMaxSum π z := by
  classical
  let T := S.filter (gridIsolated π S)
  have hinj : Set.InjOn π T := by
    intro i hi j hj hij
    by_contra hne
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact (hi'.2 j (Finset.mem_erase.mpr ⟨Ne.symm hne,hj'.1⟩)) hij.symm
  have hbound (i : Fin m) : |z i| ≤ absMaxOn (gridBlock π (π i)) z :=
    abs_le_absMaxOn _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  calc
    _ ≤ ∑ i ∈ T, absMaxOn (gridBlock π (π i)) z := Finset.sum_le_sum fun i _ => hbound i
    _ = ∑ h ∈ T.image π, absMaxOn (gridBlock π h) z := by
      symm
      apply Finset.sum_image
      exact fun a ha b hb hab => hinj ha hb hab
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun h _ _ => absMaxOn_nonneg _ _)

#print axioms gridTopSum_nonneg
#print axioms sum_abs_le_gridTopSum
#print axioms gridTopSum_attained
#print axioms gridTopSum_le
#print axioms gridTopSum_mono
#print axioms absMaxOn_attained
#print axioms blockMaxSum_le_gridTopSum
#print axioms gridAverageMax_le_gridTopSum
#print axioms isolated_sum_le_blockMaxSum
end
end APSS
