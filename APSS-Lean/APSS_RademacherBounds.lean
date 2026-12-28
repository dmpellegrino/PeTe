module
public import APSS_RademacherMoments
import all APSS_RademacherMoments
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.MeanInequalitiesPow

public section
open scoped BigOperators
namespace APSS

@[expose] noncomputable def radMean (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ σ, f σ) / (2:ℝ)^n

theorem radMean_const (n : ℕ) (c : ℝ) :
    radMean n (fun _ => c) = c := by
  simp [radMean]

theorem radMean_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (h : ∀ σ, f σ ≤ g σ) : radMean n f ≤ radMean n g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => h σ) (by positivity)

theorem radMean_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    radMean n (fun σ => f σ + g σ) = radMean n f + radMean n g := by
  simp [radMean, Finset.sum_add_distrib, add_div]

theorem radMean_mul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    radMean n (fun σ => c*f σ) = c*radMean n f := by
  unfold radMean
  rw [← Finset.mul_sum]
  ring

theorem radMean_split (n : ℕ) (f : (Fin (n+1) → Bool) → ℝ) :
    radMean (n+1) f = radMean n (fun σ =>
      (f (Fin.snoc σ true)+f (Fin.snoc σ false))/2) := by
  unfold radMean
  rw [rad_sum_succ, ← Finset.sum_div, pow_succ]
  ring

def signedClass (x : ℝ) (h : Option Bool) : ℝ :=
  h.elim 0 (fun b => radSign b*x)

theorem signedClass_sup (x : ℝ) : (⨆ h : Option Bool, signedClass x h) = |x| := by
  apply le_antisymm
  · apply ciSup_le
    intro h
    cases h with
    | none => exact abs_nonneg x
    | some b =>
      cases b
      · simp [signedClass, radSign, neg_le_abs]
      · simp [signedClass, radSign, le_abs_self]
  · by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      calc
        x = signedClass x (some true) := by simp [signedClass, radSign]
        _ ≤ _ := le_ciSup (Set.finite_range (signedClass x)).bddAbove (some true)
    · rw [abs_of_nonpos (le_of_not_ge hx)]
      calc
        -x = signedClass x (some false) := by simp [signedClass, radSign]
        _ ≤ _ := le_ciSup (Set.finite_range (signedClass x)).bddAbove (some false)

/-- The coordinate-maxima argument needs only this single-coordinate lower
bound, which follows directly from contraction (constant one), without
the complete Khintchine inequality. -/
theorem rad_coordinate_lower (n : ℕ) (b : Fin n → ℝ) (j : Fin n)
    (q : ℝ) (hq : 1 ≤ q) :
    |b j|^q ≤ radMean n (fun σ => |∑ i, radSign (σ i)*b i|^q) := by
  classical
  let a : Option Bool → Fin n → ℝ := fun h i => signedClass (b i) h
  let φ : Fin n → ℝ → ℝ := fun i u => if i=j then u else 0
  have hφ0 (i : Fin n) : φ i 0 = 0 := by simp [φ]
  have hφ (i : Fin n) (u v : ℝ) : |φ i u-φ i v| ≤ (1:ℝ)*|u-v| := by
    by_cases h : i=j <;> simp [φ,h]
  have hz : ∃ h, ∀ i, a h i = 0 := ⟨none, fun _ => rfl⟩
  have hc := finite_rademacher_power_contraction n a φ (fun _ => 1) q hq
    (fun _ => zero_le_one) hφ0 hφ hz
  have hleft (σ : Fin n → Bool) (h : Option Bool) :
      (∑ i, radSign (σ i)*φ i (a h i)) = signedClass (radSign (σ j)*b j) h := by
    simp only [φ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    cases h with
    | none => simp [a, signedClass]
    | some k => simp [a, signedClass]; ring
  have hright (σ : Fin n → Bool) (h : Option Bool) :
      (∑ i, radSign (σ i)*((1:ℝ)*a h i)) =
        signedClass (∑ i, radSign (σ i)*b i) h := by
    cases h with
    | none => simp [a, signedClass]
    | some k =>
      simp only [one_mul, a, signedClass, Option.elim, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  have habs (k : Bool) : |radSign k| = 1 := by cases k <;> norm_num [radSign]
  simp_rw [hleft, hright, signedClass_sup, abs_mul, habs, one_mul] at hc
  have hc' := div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (2:ℝ)^n)
  change radMean n (fun _ => |b j|^q) ≤
    radMean n (fun σ => |∑ i, radSign (σ i)*b i|^q) at hc'
  rwa [radMean_const] at hc'

/-- Exact second moment of a finite Rademacher sum. -/
theorem rad_second_moment (n : ℕ) (b : Fin n → ℝ) :
    radMean n (fun σ => (∑ i, radSign (σ i)*b i)^2) = ∑ i, (b i)^2 := by
  induction n with
  | zero => simp [radMean]
  | succ n ih =>
    rw [radMean_split]
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, radSign, if_true,
      Bool.false_eq_true, if_false, one_mul, neg_one_mul]
    have he (σ : Fin n → Bool) :
        (((∑ i : Fin n, (if σ i then (1:ℝ) else -1)*b i.castSucc)+b (Fin.last n))^2+
         ((∑ i : Fin n, (if σ i then (1:ℝ) else -1)*b i.castSucc)+ -b (Fin.last n))^2)/2 =
        (∑ i : Fin n, radSign (σ i)*b i.castSucc)^2 + (b (Fin.last n))^2 := by
      unfold radSign
      ring
    simp_rw [he]
    rw [radMean_add, ih, radMean_const]

#print axioms radMean_const
#print axioms radMean_mono
#print axioms radMean_add
#print axioms radMean_mul
#print axioms radMean_split
#print axioms signedClass_sup
#print axioms rad_coordinate_lower
#print axioms rad_second_moment
end APSS
