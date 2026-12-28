module
public import APSS_AbsorptionDeterministic
public import APSS_AbsorptionAssembly
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Integral.Prod

public section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace APSS

abbrev MatrixTestBall (n : ℕ) (p : ℝ) :=
  {x : Fin n → ℝ // ∑ j, |x j|^p ≤ 1}

def matrixTestZero (n : ℕ) (p : ℝ) (hp : 0 < p) : MatrixTestBall n p :=
  ⟨0, by simp [Real.zero_rpow hp.ne']⟩

theorem matrixTest_abs_le_one {n : ℕ} {p : ℝ} (hp : 0 < p)
    (x : MatrixTestBall n p) (j : Fin n) : |x.val j| ≤ 1 := by
  have H : |x.val j|^p ≤ 1 :=
    (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (abs_nonneg (x.val k)) p)
      (Finset.mem_univ j)).trans x.property
  by_contra! h
  have h' := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) h hp
  rw [Real.one_rpow] at h'
  linarith

/-- A maximum over a fixed compact test space is continuous in the parameter. -/
theorem matrix_continuous_testSup {A T : Type*} [TopologicalSpace A] [TopologicalSpace T]
    [CompactSpace T] (f : A → T → ℝ) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun a => sSup (Set.range (f a))) := by
  simpa only [Set.image_univ] using
    (isCompact_univ : IsCompact (Set.univ : Set T)).continuous_sSup hf

theorem matrix_testSup_bdd {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (f : T → ℝ) (hf : Continuous f) : BddAbove (Set.range f) :=
  (isCompact_range hf).bddAbove

@[expose] noncomputable def matrixRowPower {n : ℕ} (q : ℝ)
    (v : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  |∑ j, v j * x j|^q

theorem matrixRowPower_continuous {n : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      matrixRowPower q z.1 z.2) := by
  unfold matrixRowPower
  apply Continuous.rpow_const
  · apply Continuous.abs
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_fst).mul
        ((continuous_apply j).comp continuous_snd)
  · exact fun _ => Or.inr hq

@[expose] noncomputable def matrixPowerSup {m n : ℕ} (p q : ℝ)
    (V : Fin m → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun x : MatrixTestBall n p => ∑ i, matrixRowPower q (V i) x.val)

@[expose] noncomputable def matrixOperator {m n : ℕ} (p q : ℝ)
    (V : Fin m → Fin n → ℝ) : ℝ :=
  (matrixPowerSup p q V)^(1/q)

@[expose] noncomputable def matrixSignedSup {m n : ℕ} (p q : ℝ)
    (V : Fin m → Fin n → ℝ) (σ : Fin m → Bool) : ℝ :=
  sSup (Set.range fun x : MatrixTestBall n p =>
    ∑ i, radSign (σ i) * matrixRowPower q (V i) x.val)

@[expose] noncomputable def matrixRadMoment {m n : ℕ} (p q h : ℝ)
    (V : Fin m → Fin n → ℝ) : ℝ :=
  radLp m (matrixSignedSup p q V) h

theorem matrixPowerSup_continuous {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Continuous (matrixPowerSup (m := m) (n := n) p q) := by
  letI : CompactSpace (MatrixTestBall n p) :=
    isCompact_iff_compactSpace.mp (power_ball_compact n p hp)
  apply matrix_continuous_testSup
  apply continuous_finsetSum
  intro i _
  exact (matrixRowPower_continuous (n := n) hq).comp
    (show Continuous (fun z : (Fin m → Fin n → ℝ) × MatrixTestBall n p =>
      (z.1 i, z.2.val)) from
      ((continuous_apply i).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))

theorem matrixSignedSup_continuous {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (σ : Fin m → Bool) :
    Continuous (fun V : Fin m → Fin n → ℝ => matrixSignedSup p q V σ) := by
  letI : CompactSpace (MatrixTestBall n p) :=
    isCompact_iff_compactSpace.mp (power_ball_compact n p hp)
  apply matrix_continuous_testSup
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((matrixRowPower_continuous (n := n) hq).comp
    (show Continuous (fun z : (Fin m → Fin n → ℝ) × MatrixTestBall n p =>
      (z.1 i, z.2.val)) from
      ((continuous_apply i).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))

theorem matrixOperator_continuous {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Continuous (matrixOperator (m := m) (n := n) p q) :=
  (matrixPowerSup_continuous hp hq.le).rpow_const (fun _ => Or.inr (by positivity))

theorem matrixPowerSup_bdd {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (V : Fin m → Fin n → ℝ) :
    BddAbove (Set.range fun x : MatrixTestBall n p => ∑ i, matrixRowPower q (V i) x.val) := by
  letI : CompactSpace (MatrixTestBall n p) :=
    isCompact_iff_compactSpace.mp (power_ball_compact n p hp)
  apply matrix_testSup_bdd
  apply continuous_finsetSum
  intro i _
  exact (matrixRowPower_continuous hq).comp
    (continuous_const.prodMk continuous_subtype_val)

theorem matrixSignedSup_bdd {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (V : Fin m → Fin n → ℝ) (σ : Fin m → Bool) :
    BddAbove (Set.range fun x : MatrixTestBall n p =>
      ∑ i, radSign (σ i) * matrixRowPower q (V i) x.val) := by
  letI : CompactSpace (MatrixTestBall n p) :=
    isCompact_iff_compactSpace.mp (power_ball_compact n p hp)
  apply matrix_testSup_bdd
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((matrixRowPower_continuous hq).comp
    (continuous_const.prodMk continuous_subtype_val))

theorem matrixPowerSup_nonneg {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (V : Fin m → Fin n → ℝ) : 0 ≤ matrixPowerSup p q V := by
  have H := le_csSup (matrixPowerSup_bdd hp hq.le V)
    (Set.mem_range_self (f := fun x : MatrixTestBall n p =>
      ∑ i, matrixRowPower q (V i) x.val) (matrixTestZero n p hp))
  simpa [matrixPowerSup, matrixTestZero, matrixRowPower, Real.zero_rpow hq.ne'] using H

theorem matrixSignedSup_nonneg {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (V : Fin m → Fin n → ℝ) (σ : Fin m → Bool) : 0 ≤ matrixSignedSup p q V σ := by
  have H := le_csSup (matrixSignedSup_bdd hp hq.le V σ)
    (Set.mem_range_self (f := fun x : MatrixTestBall n p =>
      ∑ i, radSign (σ i) * matrixRowPower q (V i) x.val) (matrixTestZero n p hp))
  simpa [matrixSignedSup, matrixTestZero, matrixRowPower, Real.zero_rpow hq.ne'] using H

theorem matrixSignedSup_le_powerSup {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (V : Fin m → Fin n → ℝ) (σ : Fin m → Bool) :
    matrixSignedSup p q V σ ≤ matrixPowerSup p q V := by
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  refine le_trans (b := ∑ i, matrixRowPower q (V i) x.val)
    (Finset.sum_le_sum (fun i _ => ?_)) ?_
  · have hs : radSign (σ i) ≤ 1 := (le_abs_self _).trans (le_of_eq (radSign_abs _))
    simpa [matrixRowPower] using mul_le_mul_of_nonneg_right hs
      (Real.rpow_nonneg (abs_nonneg (∑ j, V i j * x.val j)) q)
  · exact le_csSup (matrixPowerSup_bdd hp hq.le V) (Set.mem_range_self x)

theorem matrixOperator_pow {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (V : Fin m → Fin n → ℝ) : (matrixOperator p q V)^q = matrixPowerSup p q V := by
  unfold matrixOperator
  rw [← Real.rpow_mul (matrixPowerSup_nonneg hp hq V), one_div_mul_cancel hq.ne', Real.rpow_one]

theorem matrixRadMoment_continuous {m n : ℕ} {p q h : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h) :
    Continuous (matrixRadMoment (m := m) (n := n) p q h) := by
  unfold matrixRadMoment radLp radMean
  apply Continuous.rpow_const
  · exact (continuous_finsetSum _ fun σ _ =>
       (matrixSignedSup_continuous hp hq σ).rpow_const (fun _ => Or.inr hh.le)).div_const _
  · exact fun _ => Or.inr (by positivity)

theorem matrixRadMoment_pow {m n : ℕ} {p q h : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hh : 0 < h) (V : Fin m → Fin n → ℝ) :
    (matrixRadMoment p q h V)^h =
      (∑ σ, (matrixSignedSup p q V σ)^h) / (2:ℝ)^m := by
  unfold matrixRadMoment radLp radMean
  have hbase : 0 ≤ (∑ σ, (matrixSignedSup p q V σ)^h) / (2:ℝ)^m :=
    div_nonneg (Finset.sum_nonneg fun σ _ =>
      Real.rpow_nonneg (matrixSignedSup_nonneg hp hq V σ) _) (by positivity)
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hh.ne', Real.rpow_one]

#print axioms MatrixTestBall
#print axioms matrixTestZero
#print axioms matrixTest_abs_le_one
#print axioms matrix_continuous_testSup
#print axioms matrix_testSup_bdd
#print axioms matrixRowPower
#print axioms matrixRowPower_continuous
#print axioms matrixPowerSup
#print axioms matrixOperator
#print axioms matrixSignedSup
#print axioms matrixRadMoment
#print axioms matrixPowerSup_continuous
#print axioms matrixSignedSup_continuous
#print axioms matrixOperator_continuous
#print axioms matrixPowerSup_bdd
#print axioms matrixSignedSup_bdd
#print axioms matrixPowerSup_nonneg
#print axioms matrixSignedSup_nonneg
#print axioms matrixSignedSup_le_powerSup
#print axioms matrixOperator_pow
#print axioms matrixRadMoment_continuous
#print axioms matrixRadMoment_pow
end APSS
