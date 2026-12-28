module
public import APSS_MatrixSupremaMoments
import all APSS_MatrixSuprema
import all APSS_RademacherMoments
public import APSS_RowSupremumLaw
public import APSS_SymmetrizationSigned

public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS

@[expose] noncomputable def matrixPairSup {m n : ℕ} (p q : ℝ)
    (a : Fin m → ℝ) (z : Fin m → (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  sSup (Set.range fun x : MatrixTestBall n p =>
    ∑ i, a i * (matrixRowPower q (z i).1 x.val - matrixRowPower q (z i).2 x.val))

theorem matrixPairSup_continuous {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (a : Fin m → ℝ) : Continuous (matrixPairSup (n := n) p q a) := by
  letI : CompactSpace (MatrixTestBall n p) :=
    isCompact_iff_compactSpace.mp (power_ball_compact n p hp)
  apply matrix_continuous_testSup
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul continuous_const
  apply Continuous.sub
  · exact (matrixRowPower_continuous (n := n) hq).comp
      (show Continuous (fun z : (Fin m → (Fin n → ℝ) × (Fin n → ℝ)) × MatrixTestBall n p =>
        ((z.1 i).1, z.2.val)) from
        (continuous_fst.comp ((continuous_apply i).comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))
  · exact (matrixRowPower_continuous (n := n) hq).comp
      (show Continuous (fun z : (Fin m → (Fin n → ℝ) × (Fin n → ℝ)) × MatrixTestBall n p =>
        ((z.1 i).2, z.2.val)) from
        (continuous_snd.comp ((continuous_apply i).comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))

theorem matrixPairSup_bdd {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (a : Fin m → ℝ) (z : Fin m → (Fin n → ℝ) × (Fin n → ℝ)) :
    BddAbove (Set.range fun x : MatrixTestBall n p =>
      ∑ i, a i * (matrixRowPower q (z i).1 x.val - matrixRowPower q (z i).2 x.val)) := by
  letI : CompactSpace (MatrixTestBall n p) :=
    isCompact_iff_compactSpace.mp (power_ball_compact n p hp)
  apply matrix_testSup_bdd
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul
    (((matrixRowPower_continuous (n := n) hq).comp
        (continuous_const.prodMk continuous_subtype_val)).sub
      ((matrixRowPower_continuous (n := n) hq).comp
        (continuous_const.prodMk continuous_subtype_val)))

theorem matrixPairSup_nonneg {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a : Fin m → ℝ) (z : Fin m → (Fin n → ℝ) × (Fin n → ℝ)) :
    0 ≤ matrixPairSup p q a z := by
  have H := le_csSup (matrixPairSup_bdd hp hq.le a z)
    (Set.mem_range_self (f := fun x : MatrixTestBall n p =>
      ∑ i, a i * (matrixRowPower q (z i).1 x.val -
        matrixRowPower q (z i).2 x.val)) (matrixTestZero n p hp))
  simpa [matrixPairSup, matrixTestZero, matrixRowPower, Real.zero_rpow hq.ne'] using H

theorem matrixPairSup_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (a : Fin m → ℝ)
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) :
    Measurable (fun w : Ω × Ω => matrixPairSup p q a
      (fun i => (fun j => X i j w.1, fun j => X i j w.2))) := by
  apply (matrixPairSup_continuous hp hq a).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  exact ((measurable_pi_iff.mpr (hX i)).comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr (hX i)).comp measurable_snd)

theorem matrixRowSupremum_measurable {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Measurable (fun z : Fin m → (Fin n → ℝ) × (Fin n → ℝ) =>
      sSup (Set.range fun x : MatrixTestBall n p =>
        ∑ i, (matrixRowPower q (z i).1 x.val - matrixRowPower q (z i).2 x.val))) := by
  have H : Measurable (fun z : Fin m → (Fin n → ℝ) × (Fin n → ℝ) =>
    matrixPairSup p q (fun _ => 1) z) :=
    (matrixPairSup_continuous (m := m) (n := n) hp hq (fun _ => 1)).measurable
  simpa only [matrixPairSup, one_mul] using H

theorem matrixSignedPairSup_le {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (V W : Fin m → Fin n → ℝ) (σ : Fin m → Bool) :
    matrixPairSup p q (fun i => radSign (σ i)) (fun i => (V i,W i)) ≤
      matrixSignedSup p q V σ + matrixSignedSup p q W (fun i => !(σ i)) := by
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  unfold matrixPairSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  have hsign (i : Fin m) : radSign (!(σ i)) = -radSign (σ i) := by
    cases σ i <;> simp [radSign]
  simp only
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hV := le_csSup (matrixSignedSup_bdd hp hq.le V σ)
    (Set.mem_range_self (f := fun x : MatrixTestBall n p =>
      ∑ i, radSign (σ i)*matrixRowPower q (V i) x.val) x)
  have hW := le_csSup (matrixSignedSup_bdd hp hq.le W (fun i => !(σ i)))
    (Set.mem_range_self (f := fun x : MatrixTestBall n p =>
      ∑ i, radSign (!(σ i))*matrixRowPower q (W i) x.val) x)
  change _ ≤ matrixSignedSup p q V σ at hV
  change _ ≤ matrixSignedSup p q W (fun i => !(σ i)) at hW
  simp_rw [hsign, neg_mul, Finset.sum_neg_distrib] at hW
  linarith

#print axioms matrixPairSup
#print axioms matrixPairSup_continuous
#print axioms matrixPairSup_bdd
#print axioms matrixPairSup_nonneg
#print axioms matrixPairSup_measurable
#print axioms matrixRowSupremum_measurable
#print axioms matrixSignedPairSup_le
end APSS
