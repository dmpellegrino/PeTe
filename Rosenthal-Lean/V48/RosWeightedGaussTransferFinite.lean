import RosWeightedGaussTransferSpecial
open Finset
namespace RosWeighted
noncomputable section

def complexFiniteMean {A : Type} [Fintype A] (f : A → ℂ) : ℂ :=
  (∑ x, f x)/(Fintype.card A:ℂ)

theorem complexFiniteMean_sub {A : Type} [Fintype A] (f g : A → ℂ) :
    complexFiniteMean f - complexFiniteMean g = complexFiniteMean (fun x => f x-g x) := by
  unfold complexFiniteMean
  rw [sum_sub_distrib,sub_div]

theorem complexFiniteMean_fourier {A T : Type} [Fintype A] (S : Finset T) (b : T → ℂ)
    (f : T → A → ℂ) :
    complexFiniteMean (fun x => ∑ t ∈ S, b t*f t x) =
      ∑ t ∈ S, b t*complexFiniteMean (f t) := by
  classical
  unfold complexFiniteMean
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro t ht
  rw [← mul_sum,mul_div_assoc]

theorem complexFiniteMean_real {A : Type} [Fintype A] (f : A → ℝ) :
    complexFiniteMean (fun x => (f x:ℂ)) = (finiteMean f:ℂ) := by
  simp [complexFiniteMean,finiteMean,Complex.ofReal_sum,Complex.ofReal_div]

theorem norm_complexFiniteMean_le {A : Type} [Fintype A] (f : A → ℂ) :
    ‖complexFiniteMean f‖ ≤ finiteMean (fun x => ‖f x‖) := by
  unfold complexFiniteMean finiteMean
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem truncatedNormPower_nonneg {E : Type} [SeminormedAddCommGroup E] (p H : ℝ) (hH : 0 ≤ H) (z : E) :
    0 ≤ truncatedNormPower p H z :=
  Real.rpow_nonneg (le_min (norm_nonneg _) hH) _

theorem truncatedNormPower_upper {E : Type} [SeminormedAddCommGroup E] (p H : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H) (z : E) :
    truncatedNormPower p H z ≤ H^p :=
  Real.rpow_le_rpow (le_min (norm_nonneg _) hH) (min_le_right _ _) hp

theorem radial_error_global {E : Type} [SeminormedAddCommGroup E]
    (p H R ε : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H) (hR : 0 < R) (hε : 0 ≤ ε)
    (g : E → ℂ) (hBound : ∀ z, ‖g z‖ ≤ H^p+ε)
    (hLocal : ∀ z, ‖z‖ ≤ R → ‖g z-(truncatedNormPower p H z:ℂ)‖ ≤ ε) (z : E) :
    ‖g z-(truncatedNormPower p H z:ℂ)‖ ≤ ε+(2*H^p/R^2)*‖z‖^2 := by
  have hscale : 0 ≤ (2*H^p/R^2) := by positivity
  by_cases hz : ‖z‖ ≤ R
  · exact (hLocal z hz).trans (le_add_of_nonneg_right (mul_nonneg hscale (sq_nonneg _)))
  · have hh : R^2 ≤ ‖z‖^2 := pow_le_pow_left₀ hR.le (le_of_not_ge hz) _
    have hterm := mul_le_mul_of_nonneg_left hh hscale
    have hmul : (2*H^p/R^2)*R^2 = 2*H^p := by field_simp
    rw [hmul] at hterm
    calc
      _ ≤ ‖g z‖+‖(truncatedNormPower p H z:ℂ)‖ := norm_sub_le _ _
      _ ≤ H^p+ε+H^p := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (truncatedNormPower_nonneg p H hH z)]
        exact add_le_add (hBound z) (truncatedNormPower_upper p H hp hH z)
      _ ≤ _ := by linarith

theorem finite_radial_error {E A : Type} [SeminormedAddCommGroup E] [Fintype A] [Nonempty A]
    (p H R ε : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H) (hR : 0 < R) (hε : 0 ≤ ε)
    (g : E → ℂ) (hBound : ∀ z, ‖g z‖ ≤ H^p+ε)
    (hLocal : ∀ z, ‖z‖ ≤ R → ‖g z-(truncatedNormPower p H z:ℂ)‖ ≤ ε)
    (Z : A → E) (V : ℝ) (hV : finiteMean (fun x => ‖Z x‖^2) ≤ V) :
    ‖complexFiniteMean (fun x => g (Z x))-(finiteMean (fun x => truncatedNormPower p H (Z x)):ℂ)‖ ≤
      ε+(2*H^p/R^2)*V := by
  rw [← complexFiniteMean_real,complexFiniteMean_sub]
  refine (norm_complexFiniteMean_le _).trans ?_
  unfold finiteMean at *
  have hA : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (∑ x : A, (ε+(2*H^p/R^2)*‖Z x‖^2))/(Fintype.card A:ℝ) :=
      div_le_div_of_nonneg_right
        (sum_le_sum fun x _ => radial_error_global p H R ε hp hH hR hε g hBound hLocal (Z x))
        hA.le
    _ = ε+(2*H^p/R^2)*((∑ x : A, ‖Z x‖^2)/(Fintype.card A:ℝ)) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,add_div,mul_div_assoc]
      field_simp
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hV (by positivity)) _

#print axioms radial_error_global
#print axioms finite_radial_error
#print axioms complexFiniteMean_fourier
end
end RosWeighted
