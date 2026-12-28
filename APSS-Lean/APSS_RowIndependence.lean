module
public import APSS_IndependentPairs
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace APSS

/-- Finite product measures regroup by rows, with no identical-law hypothesis. -/
theorem finite_pi_map_uncurry {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace E] (ν : ι → κ → Measure E)
    [∀ i j, IsProbabilityMeasure (ν i j)] :
    (Measure.pi fun i => Measure.pi (ν i)).map (MeasurableEquiv.curry ι κ E).symm =
      Measure.pi fun p : ι × κ => ν p.1 p.2 := by
  classical
  let e := MeasurableEquiv.curry ι κ E
  apply (Measure.pi_eq (μ := fun p : ι × κ => ν p.1 p.2) ?_).symm
  intro s hs
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have he : e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => Set.univ.pi fun j => s (i,j)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h i j
      exact h (i,j)
    · intro h p
      exact h p.1 p.2
  rw [he, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × κ => ν p.1 p.2 (s p))).symm

/-- Row vectors of a matrix with independent measurable entries are independent. -/
theorem independent_entries_independent_rows {Ω ι κ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → κ → Ω → E)
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun p : ι × κ => X p.1 p.2) μ) :
    iIndepFun (fun i ω j => X i j ω) μ := by
  let ν : ι → κ → Measure E := fun i j => μ.map (X i j)
  haveI : ∀ i j, IsProbabilityMeasure (ν i j) := fun i j =>
    Measure.isProbabilityMeasure_map (hX i j).aemeasurable
  have hf (i : ι) : Measurable (fun ω j => X i j ω) :=
    measurable_pi_iff.mpr (hX i)
  have hr (i : ι) : iIndepFun (X i) μ :=
    hind.precomp (g := fun j => (i,j)) (fun _ _ h => Prod.mk.inj h |>.2)
  have hlaw (i : ι) : μ.map (fun ω j => X i j ω) = Measure.pi (ν i) :=
    (hr i).map_fun_eq_pi_map (fun j => (hX i j).aemeasurable)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)).2
  simp_rw [hlaw]
  let e := MeasurableEquiv.curry ι κ E
  apply e.symm.map_measurableEquiv_injective
  rw [finite_pi_map_uncurry, Measure.map_map e.symm.measurable
    (measurable_pi_iff.mpr hf)]
  exact hind.map_fun_eq_pi_map (fun p => (hX p.1 p.2).aemeasurable)

#print axioms finite_pi_map_uncurry
#print axioms independent_entries_independent_rows
end APSS
