module
public import APSS_RademacherTypeLarge
public section
open scoped BigOperators
namespace APSS

/-- Minkowski for the normalized finite Rademacher average. -/
theorem radMean_minkowski {m : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → (Fin m → Bool) → ℝ) (hf : ∀ i σ, 0 ≤ f i σ)
    (r : ℝ) (hr : 1 ≤ r) :
    (radMean m (fun σ => (∑ i, f i σ)^r))^(1/r) ≤
      ∑ i, (radMean m (fun σ => (f i σ)^r))^(1/r) := by
  classical
  let d : ℝ := (2:ℝ)^m
  have hd : 0 < d := by dsimp [d]; positivity
  have he (g : (Fin m → Bool) → ℝ) (hg : ∀ σ, 0 ≤ g σ) :
      (radMean m (fun σ => (g σ)^r))^(1/r) =
        (∑ σ, (g σ)^r)^(1/r) / d^(1/r) := by
    unfold radMean
    apply Real.div_rpow (Finset.sum_nonneg fun σ _ => Real.rpow_nonneg (hg σ) _) hd.le
  rw [he (fun σ => ∑ i, f i σ) (fun σ => Finset.sum_nonneg fun i _ => hf i σ)]
  simp_rw [he (f _) (hf _)]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (finite_minkowski_nonneg Finset.univ f hf r hr)
    (Real.rpow_nonneg hd.le _)

/-- Mixed Rademacher estimate, in power form, with dimension-free constant.
The two first inequalities of V68 (linear) use this estimate. -/
theorem mixed_rademacher_linear {m n : ℕ} (v : Fin m → Fin n → ℝ)
    (s h : ℝ) (hs : 0 < s) (hsh : s ≤ h) (k : ℕ) (hk : h ≤ k) :
    (radMean m (fun σ => (∑ j, |∑ i, radSign (σ i)*v i j|^s)^(h/s)))^(s/h) ≤
      (2*(k.factorial : ℝ)*Real.exp (1/2))^(s/h) *
        ∑ j, (∑ i, (v i j)^2)^(s/2) := by
  have hh : 0 < h := hs.trans_le hsh
  have hr : 1 ≤ h/s := (le_div_iff₀ hs).2 (by simpa using hsh)
  have he : 1/(h/s) = s/h := by field_simp
  have hfexp (j : Fin n) (σ : Fin m → Bool) :
      (|∑ i, radSign (σ i)*v i j|^s)^(h/s) =
        |∑ i, radSign (σ i)*v i j|^h := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  have H := radMean_minkowski (fun (j : Fin n) σ => |∑ i, radSign (σ i)*v i j|^s)
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (h/s) hr
  rw [he] at H
  simp_rw [hfexp] at H
  refine H.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have H' := Real.rpow_le_rpow
    (radMean_nonneg _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
    (rad_scalar_power_bound m (fun i => v i j) h hh k hk)
    (by positivity : 0 ≤ s/h)
  refine H'.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _)]
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  congr 2
  field_simp

#print axioms radMean_minkowski
#print axioms mixed_rademacher_linear
end APSS
