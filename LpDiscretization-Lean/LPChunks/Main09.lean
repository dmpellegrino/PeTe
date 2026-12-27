import Mathlib


namespace PTInterlace
open scoped Topology

/-- A linear functional nonpositive on the strict negative half-space
of another functional is its nonnegative multiple. This is the
one-constraint normal-cone argument, proved without a KKT axiom. -/
theorem halfspace_normal_multiple
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g p : E →ₗ[ℝ] ℝ) (v : E) (hv : 0 < g v)
    (h : ∀ w, g w < 0 → p w ≤ 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧ p = lam • g := by
  have hpv : 0 ≤ p v := by
    have hh := h (-v) (by rw [map_neg]; linarith only [hv])
    rw [map_neg] at hh
    linarith only [hh]
  have hk_le : ∀ w, g w = 0 → p w ≤ 0 := by
    intro w hw
    by_contra! hp
    let t := p w / (2*(p v+1))
    have hd : 0 < 2*(p v+1) := by linarith only [hpv]
    have ht : 0 < t := div_pos hp hd
    have ht' : t*(2*(p v+1)) = p w :=
      (div_mul_cancel₀ _ (ne_of_gt hd))
    have hg : g (w-t • v) < 0 := by
      rw [map_sub, map_smul, hw, smul_eq_mul, zero_sub]
      exact neg_neg_of_pos (mul_pos ht hv)
    have hh := h (w-t • v) hg
    rw [map_sub, map_smul, smul_eq_mul] at hh
    have hprod : 0 ≤ t*p v := mul_nonneg ht.le hpv
    nlinarith only [hh, ht', ht, hprod]
  have hk : ∀ w, g w = 0 → p w = 0 := by
    intro w hw
    have h1 := hk_le w hw
    have h2 := hk_le (-w) (by rw [map_neg, hw, neg_zero])
    rw [map_neg] at h2
    linarith only [h1,h2]
  refine ⟨p v / g v, div_nonneg hpv hv.le, ?_⟩
  ext w
  have hkernel : g (w-(g w/g v) • v) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hv), sub_self]
  have hh := hk _ hkernel
  rw [map_sub, map_smul, smul_eq_mul] at hh
  change p w = (p v/g v)*g w
  have he : (g w/g v)*p v = (p v/g v)*g w := by ring
  linarith only [hh, he]

/-- A strictly negative derivative along a line gives a strictly
feasible point at some positive parameter. -/
theorem negative_direction_enters (f : ℝ → ℝ) (d : ℝ)
    (hf : HasDerivAt f d 0) (hd : d < 0) :
    ∃ t : ℝ, 0 < t ∧ f t < f 0 := by
  have hlim := hf.tendsto_slope_zero_right
  have he : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
      t⁻¹ * (f t-f 0) < 0 := by
    have h := hlim (IsOpen.mem_nhds isOpen_Iio hd)
    simpa only [zero_add, smul_eq_mul, Set.mem_Iio] using h
  have ht : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < t :=
    self_mem_nhdsWithin
  obtain ⟨t, htp, hneg⟩ := (ht.and he).exists
  refine ⟨t,htp,?_⟩
  have hn : f t-f 0 < 0 := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr htp.le) hh)) hneg
  linarith only [hn]

/-- Active-constraint normal equation for a differentiable sublevel,
using directional derivatives and the geometric supporting inequality.
The derivative is expressed as a linear functional; its concrete
formula for power moments is a separate calculus obligation. -/
theorem active_normal_multiple
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (g p : E →ₗ[ℝ] ℝ) (v : E) (T : ℝ)
    (hactive : F v = T) (hgv : 0 < g v)
    (hder : ∀ w, HasDerivAt (fun t : ℝ => F (v+t • w)) (g w) 0)
    (hsupport : ∀ x, F x ≤ T → p (x-v) ≤ 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧ p = lam • g := by
  apply halfspace_normal_multiple g p v hgv
  intro w hw
  obtain ⟨t, ht, hF⟩ := negative_direction_enters
    (fun t : ℝ => F (v+t • w)) (g w) (hder w) hw
  have hfeas : F (v+t • w) ≤ T := by
    simpa only [zero_smul, add_zero, hactive] using hF.le
  have hh := hsupport (v+t • w) hfeas
  have he : v+t • w-v = t • w := by abel
  rw [he, map_smul, smul_eq_mul] at hh
  by_contra! hpos
  exact (not_lt_of_ge hh) (mul_pos ht hpos)

/-- Uniqueness and the uniform bound on the multiplier, once the
normal equation and the positive Euler pairing are available. -/
theorem normal_multiplier_unique_bound
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g p : E →ₗ[ℝ] ℝ) (v : E) (T lam : ℝ)
    (hT : 0 < T) (hg : g v = T) (hp : p = lam • g)
    (hd : p v ≤ 1/4) (hl : 0 ≤ lam) :
    (0 ≤ lam ∧ lam ≤ 1/(4*T)) ∧
      ∀ mu : ℝ, p = mu • g → mu = lam := by
  have he : p v = lam*T := by rw [hp]; simp [hg, smul_eq_mul]
  refine ⟨⟨hl, ?_⟩, ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < 4*T)).2
    linarith only [he,hd]
  · intro mu hmu
    have he' : p v = mu*T := by rw [hmu]; simp [hg, smul_eq_mul]
    have hz : (mu-lam)*T = 0 := by linarith only [he,he']
    rcases mul_eq_zero.mp hz with h | h
    · exact sub_eq_zero.mp h
    · exact (ne_of_gt hT h).elim

#print axioms halfspace_normal_multiple
#print axioms negative_direction_enters
#print axioms active_normal_multiple
#print axioms normal_multiplier_unique_bound

end PTInterlace


namespace PTInterlace
open scoped BigOperators

/-- Reducing absolute powers to powers of squares avoids differentiating
absolute value at zero. This identity is valid for every real exponent. -/
theorem abs_rpow_square_form (x Q : ℝ) :
    |x|^Q = (x^2)^(Q/2) := by
  have he : (2 : ℝ)*(Q/2) = Q := by ring
  calc
    |x|^Q = |x|^((2 : ℝ)*(Q/2)) := by rw [he]
    _ = (|x|^(2 : ℝ))^(Q/2) := Real.rpow_mul (abs_nonneg x) _ _
    _ = _ := by rw [Real.rpow_two, sq_abs]

/-- Derivative of an absolute power along a real affine line, including
zero, for Q≥2. The coefficient is the manuscript's J_Q. -/
theorem abs_rpow_affine_deriv (Q x y : ℝ) (hQ : 2 ≤ Q) :
    HasDerivAt (fun t : ℝ => |x+t*y|^Q)
      (Q * (|x|^(Q-2)*x) * y) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => x+t*y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have hsq := hlin.pow 2
  have hpow := hsq.rpow_const (p := Q/2) (Or.inr (by linarith : 1 ≤ Q/2))
  have hform : (x^2)^(Q/2-1) = |x|^(Q-2) := by
    rw [abs_rpow_square_form x (Q-2)]
    congr 1
    ring
  convert hpow using 1
  · funext t
    exact abs_rpow_square_form (x+t*y) Q
  · simp only [zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [hform]
    ring

/-- Euler identity for the scalar coefficient J_Q(x)=|x|^(Q-2)x.
The case x=0 is handled separately, including Q=2. -/
theorem moment_euler_scalar (Q x : ℝ) (hQ : 2 ≤ Q) :
    (|x|^(Q-2)*x)*x = |x|^Q := by
  by_cases hx : x = 0
  · subst x
    simp [Real.zero_rpow (show Q ≠ 0 by linarith)]
  · have hp : 0 < |x| := abs_pos.mpr hx
    calc
      _ = |x|^(Q-2)*x^2 := by ring
      _ = |x|^(Q-2)*|x|^(2 : ℝ) := by rw [Real.rpow_two, sq_abs]
      _ = |x|^((Q-2)+2) := (Real.rpow_add hp _ _).symm
      _ = _ := by ring_nf

/-- The linear functional obtained by pairing the gradient of the
normalized moment with a direction. -/
noncomputable def momentGradient {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q : ℝ) (v : E) : E →ₗ[ℝ] ℝ where
  toFun w := ∑ j : Fin M, (|H v j|^(Q-2)*H v j)*H w j
  map_add' x y := by
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    change (∑ j : Fin M, (|H v j|^(Q-2)*H v j)*(c*H x j)) =
      c*(∑ j : Fin M, (|H v j|^(Q-2)*H v j)*H x j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem momentGradient_euler {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q : ℝ) (v : E)
    (hQ : 2 ≤ Q) :
    momentGradient H Q v v = ∑ j : Fin M, |H v j|^Q := by
  change (∑ j : Fin M, (|H v j|^(Q-2)*H v j)*H v j) =
    ∑ j : Fin M, |H v j|^Q
  exact Finset.sum_congr rfl (fun j _ => moment_euler_scalar Q (H v j) hQ)

/-- Directional derivative of the normalized Q-power moment, the
gradient pairing needed for the normal-cone theorem. -/
theorem moment_direction_deriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q : ℝ) (v w : E)
    (hQ : 2 ≤ Q) :
    HasDerivAt (fun t : ℝ => (∑ j : Fin M, |H (v+t • w) j|^Q)/Q)
      (momentGradient H Q v w) 0 := by
  have hs : HasDerivAt
      (fun t : ℝ => ∑ j : Fin M, |H v j+t*H w j|^Q)
      (∑ j : Fin M, Q*(|H v j|^(Q-2)*H v j)*H w j) 0 :=
    HasDerivAt.sum (fun j _ => abs_rpow_affine_deriv Q (H v j) (H w j) hQ)
  have h := hs.div_const Q
  convert h using 1
  · funext t
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · change (∑ j : Fin M, (|H v j|^(Q-2)*H v j)*H w j) =
      (∑ j : Fin M, Q*(|H v j|^(Q-2)*H v j)*H w j)/Q
    have hsum : (∑ j : Fin M, Q*(|H v j|^(Q-2)*H v j)*H w j) =
        Q*(∑ j : Fin M, (|H v j|^(Q-2)*H v j)*H w j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum, mul_comm Q, mul_div_cancel_right₀ _ (show Q ≠ 0 by linarith)]

#print axioms abs_rpow_square_form
#print axioms abs_rpow_affine_deriv
#print axioms moment_euler_scalar
#print axioms momentGradient_euler
#print axioms moment_direction_deriv

end PTInterlace

