import LPChunks.Main09
import LPChunks.Main11
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- The derivative of a convex real function supports its graph at zero. -/
theorem convex_line_support (f : ℝ → ℝ) (d : ℝ)
    (hc : ConvexOn ℝ Set.univ f) (hd : HasDerivAt f d 0) :
    d ≤ f 1-f 0 := by
  have h := hc.le_slope_of_hasDerivAt (Set.mem_univ (0:ℝ))
    (Set.mem_univ (1:ℝ)) zero_lt_one hd
  simpa [slope, vsub_eq_sub, smul_eq_mul] using h

/-- The normalized moment is convex on each affine line. -/
theorem moment_line_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q : ℝ) (v w : E)
    (hQ : 2 ≤ Q) :
    ConvexOn ℝ Set.univ (fun t : ℝ => (∑ j : Fin M, |H (v+t • w) j|^Q)/Q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hQ0 : 0 < Q := by linarith
  have hs : (∑ j : Fin M, |H (v+(a*x+b*y) • w) j|^Q) ≤
      a*(∑ j : Fin M, |H (v+x • w) j|^Q)+
      b*(∑ j : Fin M, |H (v+y • w) j|^Q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have he : H (v+(a*x+b*y) • w) j =
        a*H (v+x • w) j+b*H (v+y • w) j := by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        RingHom.id_apply, smul_eq_mul]
      calc
        _ = (a+b)*H v j+(a*x+b*y)*H w j := by rw [hab, one_mul]
        _ = _ := by ring
    rw [he]
    exact abs_rpow_convex_step Q _ _ a b (by linarith) ha hb hab
  have hh := div_le_div_of_nonneg_right hs hQ0.le
  change (∑ j : Fin M, |H (v+(a*x+b*y) • w) j|^Q)/Q ≤
    a*((∑ j : Fin M, |H (v+x • w) j|^Q)/Q) +
      b*((∑ j : Fin M, |H (v+y • w) j|^Q)/Q)
  simpa only [add_div, mul_div_assoc] using hh

/-- First-order supporting inequality for the actual normalized
moment constraint, with its explicit derivative. -/
theorem moment_gradient_support {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q : ℝ) (v x : E)
    (hQ : 2 ≤ Q) :
    momentGradient H Q v (x-v) ≤
      (∑ j : Fin M, |H x j|^Q)/Q-(∑ j : Fin M, |H v j|^Q)/Q := by
  have h := convex_line_support
    (fun t : ℝ => (∑ j : Fin M, |H (v+t • (x-v)) j|^Q)/Q)
    (momentGradient H Q v (x-v)) (moment_line_convex H Q v (x-v) hQ)
    (moment_direction_deriv H Q v (x-v) hQ)
  have he : v+(x-v)=x := by abel
  simpa only [one_smul, zero_smul, add_zero, he] using h

/-- A point satisfying the multiplier normal equation minimizes the
Lagrangian globally, with a quadratic remainder. This supplies the
previously explicit saddle-minimum hypothesis. -/
theorem moment_lagrangian_minimum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q T lam : ℝ)
    (a v x : E) (hQ : 2 ≤ Q) (hlam : 0 ≤ lam)
    (hn : innerₗ E (a-v) = lam • momentGradient H Q v) :
    ‖a-v‖^2/2 + lam*((∑ j : Fin M, |H v j|^Q)-T)/Q
      + ‖x-v‖^2/2 ≤
    ‖a-x‖^2/2 + lam*((∑ j : Fin M, |H x j|^Q)-T)/Q := by
  have hg := moment_gradient_support H Q v x hQ
  have hg' := mul_le_mul_of_nonneg_left hg hlam
  have hnormal := LinearMap.congr_fun hn (x-v)
  change @inner ℝ E _ (a-v) (x-v) = lam * momentGradient H Q v (x-v) at hnormal
  have hnorm : ‖a-x‖^2 =
      ‖a-v‖^2-2*(@inner ℝ E _ (a-v) (x-v))+‖x-v‖^2 := by
    have he : a-x = (a-v)-(x-v) := by abel
    rw [he, norm_sub_sq_real]
  have he1 : lam*((∑ j : Fin M, |H v j|^Q)-T)/Q =
      lam*((∑ j : Fin M, |H v j|^Q)/Q)-lam*(T/Q) := by ring
  have he2 : lam*((∑ j : Fin M, |H x j|^Q)-T)/Q =
      lam*((∑ j : Fin M, |H x j|^Q)/Q)-lam*(T/Q) := by ring
  rw [he1,he2]
  nlinarith only [hg',hnormal,hnorm]

#print axioms convex_line_support
#print axioms moment_line_convex
#print axioms moment_gradient_support
#print axioms moment_lagrangian_minimum

end PTInterlace


namespace PTInterlace
open scoped BigOperators

noncomputable def momentConstraint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q T : ℝ) (x : E) : ℝ :=
  ((∑ j : Fin M, |H x j|^Q)-T)/Q

theorem momentConstraint_nonpos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q T : ℝ) (v : E)
    (hQ : 0 < Q) (hv : v ∈ momentSublevel H Q T) :
    momentConstraint H Q T v ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hQ.le

theorem moment_complementarity {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q T lam : ℝ) (v : E)
    (hv : v ∈ momentSublevel H Q T)
    (hi : (∑ j : Fin M, |H v j|^Q) < T → lam = 0) :
    lam * momentConstraint H Q T v = 0 := by
  have hle : (∑ j : Fin M, |H v j|^Q) ≤ T := hv
  rcases lt_or_eq_of_le hle with h | h
  · simp [hi h]
  · simp [momentConstraint, h]

/-- The manuscript's value sandwich, for actual moment constraints.
All Lagrangian-minimality and complementarity obligations are
discharged by the normal equations and the inactive-case conditions. -/
theorem moment_value_sandwich
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H K : E →ₗ[ℝ] (Fin M → ℝ)) (Q T lam mu : ℝ)
    (a v w : E) (hQ : 2 ≤ Q) (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (hv : v ∈ momentSublevel H Q T) (hw : w ∈ momentSublevel K Q T)
    (hn : innerₗ E (a-v) = lam • momentGradient H Q v)
    (hn' : innerₗ E (a-w) = mu • momentGradient K Q w)
    (hi : (∑ j : Fin M, |H v j|^Q) < T → lam = 0)
    (hi' : (∑ j : Fin M, |K w j|^Q) < T → mu = 0) :
    lam*(momentConstraint K Q T w-momentConstraint H Q T w) ≤
      ‖a-w‖^2/2-‖a-v‖^2/2 ∧
    ‖a-w‖^2/2-‖a-v‖^2/2 ≤
      mu*(momentConstraint K Q T v-momentConstraint H Q T v) := by
  have hmin := moment_lagrangian_minimum H Q T lam a v w hQ hl hn
  have hmin' := moment_lagrangian_minimum K Q T mu a w v hQ hm hn'
  have hminH : ‖a-v‖^2/2+lam*momentConstraint H Q T v+‖w-v‖^2/2 ≤
      ‖a-w‖^2/2+lam*momentConstraint H Q T w := by
    simpa only [momentConstraint, mul_div_assoc] using hmin
  have hminK : ‖a-w‖^2/2+mu*momentConstraint K Q T w+‖v-w‖^2/2 ≤
      ‖a-v‖^2/2+mu*momentConstraint K Q T v := by
    simpa only [momentConstraint, mul_div_assoc] using hmin'
  have h1 : ‖a-v‖^2/2+lam*momentConstraint H Q T v ≤
      ‖a-w‖^2/2+lam*momentConstraint H Q T w :=
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))).trans hminH
  have h2 : ‖a-w‖^2/2+mu*momentConstraint K Q T w ≤
      ‖a-v‖^2/2+mu*momentConstraint K Q T v :=
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))).trans hminK
  exact balance_feasible_saddle_sandwich _ _ _ _ _ _ lam mu h1 h2
    (moment_complementarity H Q T lam v hv hi)
    (moment_complementarity K Q T mu w hw hi')
    (momentConstraint_nonpos H Q T v (by linarith) hv)
    (momentConstraint_nonpos K Q T w (by linarith) hw) hl hm

#print axioms momentConstraint_nonpos
#print axioms moment_complementarity
#print axioms moment_value_sandwich

end PTInterlace

