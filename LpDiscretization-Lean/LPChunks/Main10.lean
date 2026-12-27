import LPChunks.Main08
import LPChunks.Main09
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators Topology

/-- A supporting functional at a strict interior point is zero.
It suffices to have continuity along every affine line. -/
theorem inactive_normal_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (p : E →ₗ[ℝ] ℝ) (v : E) (T : ℝ)
    (hstrict : F v < T)
    (hcont : ∀ w, ContinuousAt (fun t : ℝ => F (v+t • w)) 0)
    (hsupport : ∀ x, F x ≤ T → p (x-v) ≤ 0) :
    p = 0 := by
  have hp : ∀ w, p w ≤ 0 := by
    intro w
    have hc : ∀ᶠ t in 𝓝 (0 : ℝ), F (v+t • w) < T := by
      have hmem : Set.Iio T ∈ 𝓝 (F (v+(0 : ℝ) • w)) :=
        IsOpen.mem_nhds isOpen_Iio (by
          simpa only [Set.mem_Iio, zero_smul, add_zero] using hstrict)
      exact (hcont w) hmem
    have hc' : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0, F (v+t • w) < T :=
      hc.filter_mono nhdsWithin_le_nhds
    have ht : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < t :=
      self_mem_nhdsWithin
    obtain ⟨t, ht', hf⟩ := (ht.and hc').exists
    have hh := hsupport (v+t • w) hf.le
    have he : v+t • w-v = t • w := by abel
    rw [he, map_smul, smul_eq_mul] at hh
    exact le_of_not_gt (fun hpos : 0 < p w =>
      (not_lt_of_ge hh) (mul_pos ht' hpos))
  ext w
  change p w = 0
  have h1 := hp w
  have h2 := hp (-w)
  rw [map_neg] at h2
  linarith only [h1,h2]

/-- The universal quarter bound on the pairing of a residual with its
projection; the lower bound comes from the supporting inequality at zero. -/
theorem projection_delta_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (a v : E) (hc : Convex ℝ C) (hv : v ∈ C)
    (hm : ‖a-v‖ = ⨅ w : C, ‖a-(w : E)‖)
    (hz : (0 : E) ∈ C) (ha : ‖a‖ ≤ 1) :
    0 ≤ @inner ℝ E _ (a-v) v ∧ @inner ℝ E _ (a-v) v ≤ 1/4 := by
  refine ⟨projection_support_nonneg C a v hc hv hm hz, ?_⟩
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have h1 := real_inner_le_norm a v
  have h2 := mul_le_mul_of_nonneg_right ha (norm_nonneg v)
  nlinarith only [h1,h2,sq_nonneg (‖v‖-1/2)]

/-- The multiplier equation of the interlaced projections lemma,
expressed as equality of linear functionals. T is the positive
Q-th power of the moment radius. Both active and inactive cases are
included; the multiplier is unique subject to complementarity. -/
theorem moment_projection_multiplier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q T : ℝ) (a v : E)
    (hQ : 2 ≤ Q) (hT : 0 < T) (ha : ‖a‖ ≤ 1)
    (hv : v ∈ momentSublevel H Q T)
    (hm : ‖a-v‖ = ⨅ w : momentSublevel H Q T, ‖a-(w : E)‖) :
    ∃ lam : ℝ, (0 ≤ lam ∧ lam ≤ 1/(4*T)) ∧
      innerₗ E (a-v) = lam • momentGradient H Q v ∧
      (lam*T = @inner ℝ E _ (a-v) v) ∧
      ((∑ j : Fin M, |H v j|^Q) < T → lam = 0) ∧
      (∀ mu : ℝ, innerₗ E (a-v) = mu • momentGradient H Q v →
        ((∑ j : Fin M, |H v j|^Q) < T → mu = 0) → mu = lam) := by
  let C := momentSublevel H Q T
  let F : E → ℝ := fun x => (∑ j : Fin M, |H x j|^Q)/Q
  let p : E →ₗ[ℝ] ℝ := innerₗ E (a-v)
  let g := momentGradient H Q v
  have hQ0 : 0 < Q := by linarith
  have hc : Convex ℝ C := momentSublevel_convex H Q T (by linarith)
  have hz : (0 : E) ∈ C := momentSublevel_zero H Q T hQ0 hT.le
  have hs := (norm_eq_iInf_iff_real_inner_le_zero hc hv).1 hm
  have hs' : ∀ x, F x ≤ T/Q → p (x-v) ≤ 0 := by
    intro x hx
    have hx' : x ∈ C := by
      change (∑ j : Fin M, |H x j|^Q) ≤ T
      exact (div_le_div_iff_of_pos_right hQ0).mp hx
    exact hs x hx'
  have hder : ∀ w, HasDerivAt (fun t : ℝ => F (v+t • w)) (g w) 0 :=
    fun w => moment_direction_deriv H Q v w hQ
  have hdelta := projection_delta_bounds C a v hc hv hm hz ha
  have hdelta' : p v ≤ 1/4 := hdelta.2
  have hfeas : (∑ j : Fin M, |H v j|^Q) ≤ T := hv
  rcases lt_or_eq_of_le hfeas with hlt | heq
  · have hp : p = 0 := inactive_normal_zero F p v (T/Q)
      (div_lt_div_of_pos_right hlt hQ0)
      (fun w => (hder w).continuousAt) hs'
    have hpv : @inner ℝ E _ (a-v) v = 0 := by
      have h := LinearMap.congr_fun hp v
      exact h
    refine ⟨0, ⟨le_rfl, by positivity⟩, ?_, ?_, fun _ => rfl, ?_⟩
    · change p = 0 • g
      simpa using hp
    · simp [hpv]
    · intro mu _ hmu
      exact hmu hlt
  · have hgv : g v = T := (momentGradient_euler H Q v hQ).trans heq
    have hact : F v = T/Q := by dsimp [F]; rw [heq]
    obtain ⟨lam, hlam, hp⟩ := active_normal_multiple F g p v (T/Q)
      hact (by rw [hgv]; exact hT) hder hs'
    have hb := normal_multiplier_unique_bound g p v T lam hT hgv hp hdelta' hlam
    have he : lam*T = @inner ℝ E _ (a-v) v := by
      have hh := LinearMap.congr_fun hp v
      change p v = lam * g v at hh
      rw [hgv] at hh
      exact hh.symm
    refine ⟨lam, hb.1, hp, he, ?_, ?_⟩
    · intro h
      rw [heq] at h
      exact (lt_irrefl _ h).elim
    · intro mu hmu _
      exact hb.2 mu hmu

#print axioms inactive_normal_zero
#print axioms projection_delta_bounds
#print axioms moment_projection_multiplier

end PTInterlace

