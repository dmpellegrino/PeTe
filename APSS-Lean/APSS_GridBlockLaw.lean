import APSS_GridBlockMax

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact independence of Gaussian output pairs for two vectors evaluated on
the same random matrix, with an arbitrary injection of the matrix coordinates. -/
theorem gaussian_grid_pairs_independent {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x y : Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e) :
    iIndepFun (fun i (w : GSpace d) =>
      ((∑ j, A i j*x j*w (e (i,j))), (∑ j, A i j*y j*w (e (i,j))))) (stdGaussianE d) := by
  let g := fun i j (w : GSpace d) => w (e (i,j))
  have hrows := independent_entries_independent_rows (stdGaussianE d) g
    (fun i j => by dsimp [g]; fun_prop) ((stdGaussianE_coord_independent d).precomp he)
  exact hrows.comp (fun i (z : Fin n → ℝ) =>
    ((∑ j, A i j*x j*z j), (∑ j, A i j*y j*z j))) (fun i => by fun_prop)

/-- The difference of the two outputs is a Gaussian of the exact variance. -/
theorem gaussian_grid_increment_law {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x y : Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e) (i : Fin m) :
    (stdGaussianE d).map (fun w : GSpace d =>
      (∑ j, A i j*y j*w (e (i,j))) - (∑ j, A i j*x j*w (e (i,j)))) =
      gaussianReal 0 (∑ j, (⟨(A i j*(y j-x j))^2,sq_nonneg _⟩ : ℝ≥0)) := by
  have hind : iIndepFun (fun j : Fin n => fun w : GSpace d => w (e (i,j))) (stdGaussianE d) :=
    (stdGaussianE_coord_independent d).precomp
      (show Function.Injective (fun j : Fin n => e (i,j)) from
        fun a b hab => congrArg Prod.snd (he hab))
  have H := gaussian_weighted_sum_map hind (fun j => stdGaussianE_coord_law d (e (i,j)))
    (fun j => A i j*(y j-x j))
  convert H using 2
  funext w
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Regroup a finite product of probability measures over a dependent family. -/
theorem finite_pi_map_sigma_uncurry {ι : Type*} {κ : ι → Type*} {E : Type*}
    [Fintype ι] [∀ i, Fintype (κ i)] [MeasurableSpace E]
    (ν : ∀ i, κ i → Measure E) [∀ i j, IsProbabilityMeasure (ν i j)] :
    (Measure.pi fun i => Measure.pi (ν i)).map
      (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => E)).symm =
      Measure.pi fun a : Sigma κ => ν a.1 a.2 := by
  classical
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => E)
  apply (Measure.pi_eq (μ := fun a : Sigma κ => ν a.1 a.2) ?_).symm
  intro s hs
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have he : e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => Set.univ.pi fun j => s ⟨i,j⟩) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h i j
      exact h ⟨i,j⟩
    · intro h a
      exact h a.1 a.2
  rw [he, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun a : Sigma κ => ν a.1 a.2 (s a))).symm

/-- An independent family indexed by a dependent disjoint union yields
independent vectors on the separate fibers. -/
theorem independent_sigma_blocks {Ω ι E : Type*} {κ : ι → Type*}
    [Fintype ι] [∀ i, Fintype (κ i)] [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ∀ i, κ i → Ω → E)
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun a : Sigma κ => X a.1 a.2) μ) :
    iIndepFun (fun i w j => X i j w) μ := by
  let ν := fun i j => μ.map (X i j)
  haveI : ∀ i j, IsProbabilityMeasure (ν i j) := fun i j =>
    Measure.isProbabilityMeasure_map (hX i j).aemeasurable
  have hf (i : ι) : Measurable (fun w j => X i j w) := measurable_pi_iff.mpr (hX i)
  have hr (i : ι) : iIndepFun (X i) μ :=
    hind.precomp (g := fun j => ⟨i,j⟩) (fun _ _ h => by simpa using h)
  have hlaw (i : ι) : μ.map (fun w j => X i j w) = Measure.pi (ν i) :=
    (hr i).map_fun_eq_pi_map (fun j => (hX i j).aemeasurable)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)).2
  simp_rw [hlaw]
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => E)
  apply e.symm.map_measurableEquiv_injective
  rw [finite_pi_map_sigma_uncurry, Measure.map_map e.symm.measurable (measurable_pi_iff.mpr hf)]
  exact hind.map_fun_eq_pi_map (fun a => (hX a.1 a.2).aemeasurable)

/-- Grouping independent coordinates by any map preserves independence
between the subfamilies, including empty fibers. -/
theorem independent_grid_blocks {Ω ι κ E : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → E)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (π : ι → κ) :
    iIndepFun (fun h w (i : { i // π i = h }) => X i.val w) μ := by
  apply independent_sigma_blocks μ (fun h (i : { i // π i = h }) => X i.val)
      (fun h i => hX i.val)
  exact hind.precomp (Equiv.sigmaFiberEquiv π).injective

/-- Finite maxima of measurable coordinate moduli are measurable. -/
theorem measurable_absMaxOn {Ω ι : Type*} [MeasurableSpace Ω] (S : Finset ι)
    (X : ι → Ω → ℝ) (hX : ∀ i ∈ S, Measurable (X i)) :
    Measurable (fun w => absMaxOn S (fun i => X i w)) := by
  classical
  unfold absMaxOn
  apply measurable_coe_nnreal_real.comp
  induction S using Finset.induction_on with
  | empty => simpa using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ≥0)))
  | @insert i S hi ih =>
    simp only [Finset.sup_insert]
    exact (measurable_real_toNNReal.comp ((hX i (Finset.mem_insert_self i S)).abs)).sup
      (ih fun j hj => hX j (Finset.mem_insert_of_mem hj))

/-- A maximum over a fiber equals the maximum over the corresponding
filtered finite set. -/
theorem absMaxOn_fiber {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (h : κ) (z : ι → ℝ) :
    absMaxOn (gridBlock π h) z =
      absMaxOn (Finset.univ : Finset { i // π i = h }) (fun i => z i.val) := by
  apply le_antisymm
  · apply absMaxOn_le _ _ (absMaxOn_nonneg _ _)
    intro i hi
    have hh : π i = h := (Finset.mem_filter.mp hi).2
    exact abs_le_absMaxOn Finset.univ (fun i : { i // π i = h } => z i.val)
      (i := ⟨i,hh⟩) (Finset.mem_univ _)
  · apply absMaxOn_le _ _ (absMaxOn_nonneg _ _)
    intro i _
    exact abs_le_absMaxOn _ z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩)

/-- The actual differences of block maxima in the increments lemma are
independent, even if the two vectors are dependent within each coordinate. -/
theorem independent_grid_block_differences {Ω ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i w => (X i w,Y i w)) μ) (π : ι → κ) :
    iIndepFun (fun h w =>
      absMaxOn (gridBlock π h) (fun i => Y i w) -
      absMaxOn (gridBlock π h) (fun i => X i w)) μ := by
  have H := independent_grid_blocks μ (fun i w => (X i w,Y i w))
    (fun i => (hX i).prodMk (hY i)) hind π
  let g (h : κ) (z : {i // π i = h} → ℝ × ℝ) :=
    absMaxOn Finset.univ (fun i => (z i).2) - absMaxOn Finset.univ (fun i => (z i).1)
  have hg (h : κ) : Measurable (g h) := by
    apply Measurable.sub
    · exact measurable_absMaxOn _ _ (fun i _ => measurable_snd.comp (measurable_pi_apply i))
    · exact measurable_absMaxOn _ _ (fun i _ => measurable_fst.comp (measurable_pi_apply i))
  have h := H.comp g hg
  convert h using 1
  funext h w
  simp only [Function.comp_apply,g,absMaxOn_fiber]

#print axioms gaussian_grid_pairs_independent
#print axioms gaussian_grid_increment_law
#print axioms finite_pi_map_sigma_uncurry
#print axioms independent_sigma_blocks
#print axioms independent_grid_blocks
#print axioms measurable_absMaxOn
#print axioms absMaxOn_fiber
#print axioms independent_grid_block_differences
end
end APSS
