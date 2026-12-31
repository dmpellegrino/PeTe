import RosWeightedGeometricNetUnit
open Finset
namespace RosWeighted
noncomputable section
variable {J : ℕ} {l : Fin J → ℕ} {K X : Type} [NormedField K] [NormedSpace ℝ K]
    [Fintype X] [DecidableEq X] [Nonempty X]

theorem moment_le_tail_add (p H : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H) (v : X → K) :
    moment p (fun s => ‖v s‖) ≤ H^p + tailMoment p H (fun s => ‖v s‖) := by
  classical
  have h := (truncation_error p H hp hH v).2
  have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h' : rowAverage (truncatedNormPower p H) v ≤ H^p := by
    unfold rowAverage
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ ∑ _ : X, H^p := sum_le_sum fun s _ => by
        rw [truncatedNormPower_eq p H hp hH]
        exact min_le_right _ _
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  linarith

theorem mean_norm_le_one_add_moment (p : ℝ) (hp : 1 ≤ p) (v : X → K) :
    (∑ s, ‖v s‖)/(Fintype.card X:ℝ) ≤ 1+moment p (fun s => ‖v s‖) := by
  have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h (s : X) : ‖v s‖ ≤ 1+‖v s‖^p := by
    by_cases hs : ‖v s‖ ≤ 1
    · exact hs.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hs) hp
      exact (by simpa using hh : ‖v s‖ ≤ ‖v s‖^p).trans
        (le_add_of_nonneg_left zero_le_one)
  unfold moment
  calc
    _ ≤ (∑ s, (1+‖v s‖^p))/(Fintype.card X:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun s _ => h s) hc.le
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,add_div,div_self hc.ne']

theorem listGauge_mean_norm_bound (p q A : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hl : ∀ j, 0 < l j)
    (T : ((j : Fin J) → Fin (l j) → K) → X → K)
    (hT : ∀ (a : ℝ) g s, T (a • g) s = a • T g s)
    (hb : ∀ g, listGauge p g ≤ 1 → moment q (fun s => ‖T g s‖) ≤ A) :
    ∀ g, (∑ s, ‖T g s‖)/(Fintype.card X:ℝ) ≤ (1+A)*listGauge p g := by
  apply listGauge_homogeneous_bound p (1+A) hp hl
  · intro a x
    simp_rw [hT,norm_smul,← mul_sum,mul_div_assoc]
  · intro g hg
    exact (mean_norm_le_one_add_moment q hq (T g)).trans (add_le_add_left (hb g hg) _)

theorem listGauge_truncated_lipschitz (p H q A : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hH : 0 < H) (hl : ∀ j, 0 < l j)
    (T : ((j : Fin J) → Fin (l j) → K) → X → K)
    (hT : ∀ (a : ℝ) g s, T (a • g) s = a • T g s)
    (hsub : ∀ g h s, T (g-h) s = T g s-T h s)
    (hb : ∀ g, listGauge p g ≤ 1 → moment q (fun s => ‖T g s‖) ≤ A) :
    ∀ g h, |rowAverage (truncatedNormPower p H) (T g)-rowAverage (truncatedNormPower p H) (T h)| ≤
      (p*H^(p-1)*(1+A))*listGauge p (g-h) := by
  classical
  intro g h
  refine (rowAverage_lipschitz p H hp hH.le (T g) (T h)).trans ?_
  simp_rw [← hsub]
  calc
    _ ≤ (p*H^(p-1))*((1+A)*listGauge p (g-h)) :=
      mul_le_mul_of_nonneg_left (listGauge_mean_norm_bound p q A hp hq hl T hT hb (g-h))
      (by positivity)
    _ = _ := by ring

#print axioms listGauge_truncated_lipschitz
#print axioms moment_le_tail_add
end
end RosWeighted
