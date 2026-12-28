import BHProgressions.ZBlaschkeTensor
import BHProgressions.Grid
import BHProgressions.Fourier

/-!
# Discrete positive Fejér averaging

Exact multiplicities of pairs of integers, the unit mass of the concrete
discrete Fejér kernel, and its norm-one averaging estimate. The Fourier
response uses no analytic measure-theoretic identity or assumed weights.
-/

noncomputable section

open scoped BigOperators

namespace BHProgressions.Blaschke

def pairCount (L : ℕ) (k : ℤ) : ℕ :=
  ∑ j ∈ Finset.range L, ∑ l ∈ Finset.range L,
    if (j : ℤ)-(l : ℤ)=k then 1 else 0

theorem pairCount_nat (L n : ℕ) :
    pairCount L (n : ℤ) = L-n := by
  unfold pairCount
  rw [Finset.sum_comm]
  calc
    _ = ∑ l ∈ Finset.range L, if l+n<L then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hp : l+n<L
      · rw [if_pos hp, Finset.sum_eq_single (l+n)]
        · simp
        · intro j _ hj
          have he : (j : ℤ)-(l : ℤ) ≠ (n : ℤ) := by omega
          simp [he]
        · intro hn
          exact (hn (Finset.mem_range.mpr hp)).elim
      · rw [if_neg hp]
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have he : (j : ℤ)-(l : ℤ) ≠ (n : ℤ) := by omega
        simp [he]
    _ = ∑ l ∈ Finset.range (L-n), if l+n<L then 1 else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.sub_le L n))
      intro l hl hnot
      have hh := Finset.mem_range.mp hl
      have hh' : ¬ l < L-n := fun h => hnot (Finset.mem_range.mpr h)
      have hh'' : ¬ l+n<L := by omega
      simp [hh'']
    _ = ∑ _l ∈ Finset.range (L-n), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hh := Finset.mem_range.mp hl
      have hh' : l+n<L := by omega
      simp [hh']
    _ = L-n := by simp

theorem pairCount_neg (L : ℕ) (k : ℤ) :
    pairCount L (-k) = pairCount L k := by
  unfold pairCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hp : (j : ℤ)-(l : ℤ)=k
  · have hp' : (l : ℤ)-(j : ℤ) = -k := by omega
    simp [hp, hp']
  · have hp' : (l : ℤ)-(j : ℤ) ≠ -k := by omega
    simp [hp, hp']

theorem pairCount_eq (L : ℕ) (k : ℤ) :
    pairCount L k = L-k.natAbs := by
  cases k with
  | ofNat n => exact pairCount_nat L n
  | negSucc n =>
    have he : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    have hna : (Int.negSucc n).natAbs = n+1 := rfl
    rw [hna, he, pairCount_neg, pairCount_nat]

theorem natAbs_cast_real (k : ℤ) :
    (k.natAbs : ℝ) = |(k : ℝ)| := by
  cases k with
  | ofNat n => simp [abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)]
  | negSucc n =>
    have he : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    have hna : (Int.negSucc n).natAbs = n+1 := rfl
    rw [hna, he, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (by positivity)]

theorem fejerWeight_pairCount (h : ℕ) (k : ℤ) :
    fejerWeight h k = (pairCount (h+1) k : ℝ)/((h : ℝ)+1) := by
  rw [pairCount_eq]
  unfold fejerWeight
  rw [← natAbs_cast_real]
  have hp : 0 < (h : ℝ)+1 := by positivity
  by_cases hn : k.natAbs ≤ h+1
  · have hnR : (k.natAbs : ℝ) ≤ (h : ℝ)+1 := by exact_mod_cast hn
    have ha : 0 ≤ 1-(k.natAbs : ℝ)/((h : ℝ)+1) := by
      have hb := (div_le_iff₀ hp).mpr (show (k.natAbs : ℝ) ≤ 1*((h : ℝ)+1) by linarith)
      linarith
    rw [max_eq_left ha, Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
    field_simp [hp.ne']
  · have hn' : h+1 ≤ k.natAbs := by omega
    have hnR : (h : ℝ)+1 ≤ (k.natAbs : ℝ) := by exact_mod_cast hn'
    have ha : 1-(k.natAbs : ℝ)/((h : ℝ)+1) ≤ 0 := by
      have hb := (le_div_iff₀ hp).mpr (show 1*((h : ℝ)+1) ≤ (k.natAbs : ℝ) by linarith)
      linarith
    rw [max_eq_right ha, Nat.sub_eq_zero_of_le hn', Nat.cast_zero, zero_div]

abbrev PhaseGrid (N : ℕ) := Fin 1 → ZMod N

/-- The one-variable characters of the actual root-of-unity grid. -/
def phaseMode {N : ℕ} [NeZero N] (k : ℤ) (x : PhaseGrid N) : ℂ :=
  Grid.frequency (fun _ : Fin 1 => k) x

theorem phaseMode_zero {N : ℕ} [NeZero N] (x : PhaseGrid N) :
    phaseMode 0 x = 1 :=
  Grid.frequency_zero_apply x

theorem phaseMode_norm {N : ℕ} [NeZero N] (k : ℤ) (x : PhaseGrid N) :
    ‖phaseMode k x‖ = 1 :=
  Grid.frequency_norm _ _

def gridUniform (N : ℕ) [NeZero N] : ℝ := (Fintype.card (PhaseGrid N) : ℝ)⁻¹

/-- The Fejér weight on this concrete grid, including the uniform mass. -/
def gridFejerWeight {N : ℕ} [NeZero N] (h : ℕ) (x : PhaseGrid N) : ℝ :=
  gridUniform N *
    (Complex.normSq (∑ j ∈ Finset.range (h+1), phaseMode (j : ℤ) x) / ((h : ℝ)+1))

def gridFejerAvg {N : ℕ} [NeZero N] (h : ℕ) (f : PhaseGrid N → ℂ) : ℂ :=
  Fourier.avg Finset.univ (gridFejerWeight h) f

theorem gridFejerWeight_nonneg {N : ℕ} [NeZero N] (h : ℕ) (x : PhaseGrid N) :
    0 ≤ gridFejerWeight h x := by
  unfold gridFejerWeight gridUniform
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (div_nonneg (Complex.normSq_nonneg _) (by positivity))

/-- Orthogonal extraction of a single grid mode in the product defining
the Fejér kernel. The frequency box excludes aliasing. -/
theorem grid_mode_extract {N : ℕ} [NeZero N] (j l : ℕ) (k : ℤ)
    (hbox : -(N : ℤ) < (j : ℤ)-(l : ℤ)+k ∧ (j : ℤ)-(l : ℤ)+k < (N : ℤ)) :
    Fourier.avg Finset.univ (fun _ : PhaseGrid N => gridUniform N)
      (fun x => phaseMode (j : ℤ) x * star (phaseMode (l : ℤ) x) * phaseMode k x) =
      (if (j : ℤ)-(l : ℤ) = -k then 1 else 0) := by
  let ν : Fin 1 → ℤ := fun _ => (j : ℤ)
  let μ : Fin 1 → ℤ := fun _ => (l : ℤ)
  let δ : Fin 1 → ℤ := fun _ => -k
  have hb : ∀ i, -(N : ℤ) < (ν-μ-δ) i ∧ (ν-μ-δ) i < (N : ℤ) := by
    intro i
    dsimp [ν, μ, δ]
    simpa only [sub_neg_eq_add] using hbox
  have he : ν-μ=δ ↔ (j : ℤ)-(l : ℤ) = -k := by
    constructor
    · intro hv
      exact congrFun hv (0 : Fin 1)
    · intro hv
      funext i
      exact hv
  have hh := Grid.uniform_weighted_extraction ν μ δ hb
  have hneg : -δ = (fun _ : Fin 1 => k) := by
    funext i
    simp [δ]
  rw [hneg] at hh
  simpa only [Fourier.avg, gridUniform, phaseMode, ν, μ, he] using hh

/-- Expand the square of the Fejér kernel and take its exact finite Fourier
coefficient. The result is the manuscript's triangular weight. -/
theorem gridFejer_fourier {N : ℕ} [NeZero N] (h : ℕ) (k : ℤ)
    (hbox : ∀ j ∈ Finset.range (h+1), ∀ l ∈ Finset.range (h+1),
      -(N : ℤ) < (j : ℤ)-(l : ℤ)+k ∧ (j : ℤ)-(l : ℤ)+k < (N : ℤ)) :
    gridFejerAvg h (phaseMode (N := N) k) = (fejerWeight h k : ℂ) := by
  classical
  let R := Finset.range (h+1)
  let L : ℝ := (h : ℝ)+1
  let v : PhaseGrid N → ℂ := fun x => ∑ j ∈ R, phaseMode (j : ℤ) x
  have hsq (x : PhaseGrid N) : (Complex.normSq (v x) : ℂ) = v x * star (v x) :=
    (Complex.mul_conj (v x)).symm
  calc
    _ = (L : ℂ)⁻¹ * Fourier.avg Finset.univ (fun _ : PhaseGrid N => gridUniform N)
        (fun x => (v x * star (v x))*phaseMode k x) := by

      unfold gridFejerAvg Fourier.avg
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [gridFejerWeight, Complex.ofReal_mul, Complex.ofReal_div]
      change (gridUniform N : ℂ)*((Complex.normSq (v x) : ℂ)/(L : ℂ))*phaseMode k x =
        (L : ℂ)⁻¹*((gridUniform N : ℂ)*(v x*star (v x)*phaseMode k x))
      rw [hsq, div_eq_mul_inv]
      ring
    _ = (L : ℂ)⁻¹ * (∑ j ∈ R, ∑ l ∈ R,
        Fourier.avg Finset.univ (fun _ : PhaseGrid N => gridUniform N)
          (fun x => phaseMode (j : ℤ) x*star (phaseMode (l : ℤ) x)*phaseMode k x)) := by
      congr 1
      calc
        _ = Fourier.avg Finset.univ (fun _ : PhaseGrid N => gridUniform N)
            (fun x => ∑ j ∈ R, ∑ l ∈ R,
              phaseMode (j : ℤ) x*star (phaseMode (l : ℤ) x)*phaseMode k x) := by
          apply Fourier.avg_congr
          intro x _
          simp only [v, star_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        _ = _ := by
          rw [Fourier.avg_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Fourier.avg_sum]
    _ = (L : ℂ)⁻¹ * (∑ j ∈ R, ∑ l ∈ R,
        if (j : ℤ)-(l : ℤ)= -k then (1 : ℂ) else 0) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l hl
      exact grid_mode_extract j l k (hbox j hj l hl)
    _ = (L : ℂ)⁻¹*(pairCount (h+1) (-k) : ℂ) := by
      congr 1
      unfold pairCount
      simp only [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      split <;> simp
    _ = _ := by
      rw [pairCount_neg, fejerWeight_pairCount, Complex.ofReal_div, Complex.ofReal_natCast]
      change (L : ℂ)⁻¹*(pairCount (h+1) k : ℂ) =
        (pairCount (h+1) k : ℂ)/(L : ℂ)
      rw [div_eq_mul_inv, mul_comm]

/-- The positive kernel on any sufficiently large discrete grid has
unit total real mass. -/
theorem gridFejer_mass_one {N : ℕ} [NeZero N] (h : ℕ) (hN : h < N) :
    (∑ x : PhaseGrid N, gridFejerWeight h x) = 1 := by
  have hb : ∀ j ∈ Finset.range (h+1), ∀ l ∈ Finset.range (h+1),
      -(N : ℤ) < (j : ℤ)-(l : ℤ)+(0 : ℤ) ∧
        (j : ℤ)-(l : ℤ)+(0 : ℤ) < (N : ℤ) := by
    intro j hj l hl
    have hj' := Finset.mem_range.mp hj
    have hl' := Finset.mem_range.mp hl
    omega
  have hh := gridFejer_fourier (N := N) h 0 hb
  simp only [gridFejerAvg, Fourier.avg, phaseMode_zero, mul_one] at hh
  have hh' : ((∑ x : PhaseGrid N, gridFejerWeight h x : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    simpa [fejerWeight] using hh
  exact_mod_cast hh'

/-- Norm-one estimate from positivity and normalization of the kernel. -/
theorem gridFejer_norm_le {N : ℕ} [NeZero N] (h : ℕ) (hN : h < N)
    (f : PhaseGrid N → ℂ) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖gridFejerAvg h f‖ ≤ B := by
  unfold gridFejerAvg Fourier.avg
  calc
    _ ≤ ∑ x : PhaseGrid N, ‖(gridFejerWeight h x : ℂ)*f x‖ :=
      norm_sum_le _ _
    _ = ∑ x : PhaseGrid N, gridFejerWeight h x * ‖f x‖ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_mul]
      simp [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gridFejerWeight_nonneg h x)]
    _ ≤ ∑ x : PhaseGrid N, gridFejerWeight h x * B := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hf x) (gridFejerWeight_nonneg h x)
    _ = B := by rw [← Finset.sum_mul, gridFejer_mass_one h hN, one_mul]

end BHProgressions.Blaschke

#print axioms BHProgressions.Blaschke.pairCount_nat
#print axioms BHProgressions.Blaschke.pairCount_neg
#print axioms BHProgressions.Blaschke.pairCount_eq
#print axioms BHProgressions.Blaschke.natAbs_cast_real
#print axioms BHProgressions.Blaschke.fejerWeight_pairCount
#print axioms BHProgressions.Blaschke.phaseMode_zero
#print axioms BHProgressions.Blaschke.phaseMode_norm
#print axioms BHProgressions.Blaschke.gridFejerWeight_nonneg
#print axioms BHProgressions.Blaschke.grid_mode_extract
#print axioms BHProgressions.Blaschke.gridFejer_fourier
#print axioms BHProgressions.Blaschke.gridFejer_mass_one
#print axioms BHProgressions.Blaschke.gridFejer_norm_le

end
