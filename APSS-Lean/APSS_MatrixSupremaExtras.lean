module
public import APSS_MatrixSupremaPairMoments

public section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace APSS

theorem matrixSignedSup_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) (σ : Fin m → Bool) :
    Measurable (fun ω => matrixSignedSup p q (fun i j => X i j ω) σ) :=
  (matrixSignedSup_continuous hp hq σ).measurable.comp (measurable_random_matrix X hX)

theorem matrixRadMoment_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hh : 0 < h)
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) :
    Measurable (fun ω => matrixRadMoment p q h (fun i j => X i j ω)) :=
  (matrixRadMoment_continuous hp hq hh).measurable.comp (measurable_random_matrix X hX)

theorem matrixRadMoment_nonnegative {m n : ℕ} {p q h : ℝ}
    (hp : 0 < p) (hq : 0 < q) (V : Fin m → Fin n → ℝ) :
    0 ≤ matrixRadMoment p q h V := by
  unfold matrixRadMoment radLp
  exact Real.rpow_nonneg (radMean_nonneg _ fun σ =>
    Real.rpow_nonneg (matrixSignedSup_nonneg hp hq V σ) _) _

theorem matrixCopySup_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) :
    Measurable (matrixCopySup p q X) :=
  matrixPairSup_measurable hp hq _ X hX

theorem matrixSignedCopySup_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) (σ : Fin m → Bool) :
    Measurable (matrixSignedCopySup p q X σ) :=
  matrixPairSup_measurable hp hq _ X hX

theorem matrixCopySup_nonnegative {Ω : Type*} {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (X : Fin m → Fin n → Ω → ℝ) (w : Ω × Ω) :
    0 ≤ matrixCopySup p q X w :=
  matrixPairSup_nonneg hp hq _ _

theorem matrixSignedCopySup_nonnegative {Ω : Type*} {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (X : Fin m → Fin n → Ω → ℝ) (σ : Fin m → Bool) (w : Ω × Ω) :
    0 ≤ matrixSignedCopySup p q X σ w :=
  matrixPairSup_nonneg hp hq _ _

#print axioms matrixSignedSup_measurable
#print axioms matrixRadMoment_measurable
#print axioms matrixRadMoment_nonnegative
#print axioms matrixCopySup_measurable
#print axioms matrixSignedCopySup_measurable
#print axioms matrixCopySup_nonnegative
#print axioms matrixSignedCopySup_nonnegative
end APSS
