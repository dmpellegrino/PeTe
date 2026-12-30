import EscapeEstimate
noncomputable section
namespace Helson
open Real MeasureTheory Set
variable {p : ℝ}

theorem annulus_mass (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) :
    (∫ z, (Icc a 1).indicator (fun _ => (1:ℝ)) (‖z‖^2) ∂bergman p) = (1-a)^(p-1) := by
  let F := (Icc a 1).indicator (radialWeight p)
  have he (z : ℂ) : radialWeight p (‖z‖^2) • (Icc a 1).indicator (fun _ => (1:ℝ)) (‖z‖^2)
      = F (‖z‖^2) := by
    by_cases h : ‖z‖^2 ∈ Icc a 1 <;> simp [F,h]
  rw [bergman_integral hp]
  simp_rw [he]
  rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℂ => ‖z‖^2) diskArea)
    ((weight_meas p).indicator (measurableSet_Icc (a := a) (b := 1))).aestronglyMeasurable,
    disk_radius,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal pi_pos.le]
  rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha le_rfl),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu.le]
  unfold radialWeight
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(p-2)) 1,
      sub_self,integral_rpow (Or.inl (by linarith : -1 < p-2)),
      Real.zero_rpow (by linarith : p-2+1 ≠ 0),sub_zero,show p-2+1 = p-1 by ring]
  have ht := sub_pos.mpr hp
  field_simp
  ring

theorem monotone_density_bound (hp : 1 < p) {A : ℂ → ℝ} (na : ∀ z, 0 ≤ A z)
    (ma : ∫ z, A z ∂bergman p = 1)
    (ha : ∀ z u, 0 < ‖z‖ → ‖z‖ ≤ ‖u‖ → ‖u‖ < 1 → A z ≤ A u)
    {z : ℂ} (hz : 0 < ‖z‖) (hu : ‖z‖ < 1) :
    A z * (1-‖z‖^2)^(p-1) ≤ 1 := by
  letI := bergman_probability hp
  have hi : Integrable A (bergman p) := by
    by_contra h
    rw [integral_undef h] at ma
    norm_num at ma
  let f := fun u : ℂ => (Icc (‖z‖^2) 1).indicator (fun _ => (1:ℝ)) (‖u‖^2)
  have hf : Integrable f (bergman p) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((measurable_const.indicator measurableSet_Icc).comp (by fun_prop : Measurable (fun u : ℂ => ‖u‖^2))).aestronglyMeasurable
    filter_upwards with u
    by_cases h : ‖u‖^2 ∈ Icc (‖z‖^2) 1 <;> simp [f,h]
  have he := integral_mono_ae (hf.const_mul (A z)) hi (by
    filter_upwards [disk_interior hp] with u h
    by_cases h' : ‖u‖^2 ∈ Icc (‖z‖^2) 1
    · simpa [f,h'] using ha z u hz (by nlinarith [h'.1,norm_nonneg u]) h
    · simpa [f,h'] using na u)
  rw [integral_const_mul,ma] at he
  unfold f at he
  rwa [annulus_mass hp (sq_nonneg _) (by nlinarith)] at he

#print axioms monotone_density_bound

theorem compact_avg {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} (hs : IsCompact S) (hm : ∀ᵐ x ∂μ, x ∈ S)
    {s : ℝ} (ht : 0 < s) (F : X → ℂ → ℝ) (cf : Continuous F.uncurry)
    (z : ℂ) (he : ∀ x, F x (exp (-s)*z) ≤ ∫ t, F x (turn t z) ∂angleMeasure s) :
    (∫ x, F x (exp (-s)*z) ∂μ) ≤ ∫ t, (∫ x, F x (turn t z) ∂μ) ∂angleMeasure s := by
  letI := angle_probability ht
  let G := fun x t => F x (turn t z)
  have cg : Continuous G.uncurry := cf.comp (continuous_fst.prodMk
    (show Continuous (fun a : X × ℝ => turn a.2 z) by unfold turn; fun_prop))
  have hi : Integrable G.uncurry (μ.prod (angleMeasure s)) := by
    obtain ⟨C,hC⟩ := (hs.prod (isCompact_Icc (a := -π) (b := π))).bddAbove_image cg.norm.continuousOn
    apply (integrable_const C).mono' cg.aestronglyMeasurable
    have h1 : ∀ᵐ a ∂μ.prod (angleMeasure s), a.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae hm
    have h2 : ∀ᵐ a ∂μ.prod (angleMeasure s), a.2 ∈ Icc (-π) π :=
      Measure.quasiMeasurePreserving_snd.ae (angle_ae_Icc s)
    filter_upwards [h1,h2] with a ha hb
    exact hC ⟨a,⟨ha,hb⟩,rfl⟩
  have ci : Continuous (fun x => F x (exp (-s)*z)) := cf.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC⟩ := hs.bddAbove_image ci.norm.continuousOn
  have ii : Integrable (fun x => F x (exp (-s)*z)) μ :=
    (integrable_const C).mono' ci.aestronglyMeasurable (hm.mono fun x hx => hC ⟨x,hx,rfl⟩)
  exact (integral_mono ii hi.integral_prod_left he).trans_eq (integral_integral_swap (f := G) hi)

#print axioms compact_avg
end Helson
end
noncomputable section
namespace Helson
open Real MeasureTheory Set MvPolynomial
variable {n : ℕ} {p κ s : ℝ}

theorem orbit_update (t : ℝ) (j : Fin n) (y : Fin n → ℂ) (z : ℂ) :
    orbit t (Function.update y j z) = Function.update (orbit t y) j (turn t z) := by
  funext i
  by_cases h : i = j
  · subst i; simp [orbit,spin,turn]
  · simp [orbit,spin,turn,h]

theorem mean_slice (hk : 1 < κ) (hs : 0 < s) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) (y : Fin n → ℂ) (z : ℂ) :
    let F := fun x => orbitMean (polynomialDensity κ P) (Function.update y j x)
    F (exp (-s)*z) ≤ ∫ t, F (turn t z) ∂angleMeasure s := by
  let μ := (volume : Measure ℝ).restrict (Icc (-π) π)
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  let F := fun (t : ℝ) (x : ℂ) => polynomialDensity κ P (orbit t (Function.update y j x))
  have cf : Continuous F.uncurry := by
    have hc : Continuous (fun a : ℝ × ℂ => Function.update y j a.2) :=
      (show Continuous (fun a : (Fin n → ℂ) × ℂ => Function.update a.1 j a.2) from continuous_update j).comp ((continuous_const (y := y)).prodMk continuous_snd)
    let G := fun a : ℝ × ℂ => (a.1,Function.update y j a.2)
    have cg : Continuous G := continuous_fst.prodMk hc
    change Continuous (polynomialDensity κ P ∘ (Function.uncurry (orbit (n := n)) ∘ G))
    exact (polynomial_cont hk P).comp ((orbit_cont (n := n)).comp cg)
  have h := compact_avg (μ := μ) (isCompact_Icc (a := -π) (b := π)) (ae_restrict_mem measurableSet_Icc) hs F cf z (by
    intro u
    obtain ⟨Q,hQ⟩ := exists_slice P j (orbit u y)
    let B := Q.comp (Polynomial.X * Polynomial.C (turn u z))
    have he (x : ℂ) : F u (x*z) = ‖B.eval x‖^κ := by
      unfold F polynomialDensity B
      rw [orbit_update,hQ,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
        show turn u (x*z) = x*turn u z by unfold turn; ring]
    rw [he]
    simp_rw [turn,he]
    exact poisson_single hs (zero_lt_one.trans hk) B)
  dsimp only [orbitMean]
  rw [integral_div]
  exact div_le_div_of_nonneg_right h two_pi_pos.le

theorem mean_marginal_turn (hp : 1 < p) {q : (Fin n → ℂ) → ℝ} (cq : Continuous q)
    (j : Fin n) (z : ℂ) (t : ℝ) :
    coordDensity p (orbitMean q) j (turn t z) = coordDensity p (orbitMean q) j z := by
  let f := fun y => orbitMean q (Function.update y j (turn t z))
  have cf : Continuous f := (orbit_cont_mean cq).comp
    ((continuous_update j).comp (continuous_id.prodMk continuous_const))
  have ht : MeasurePreserving (orbit t) (bergmanLaw n p) (bergmanLaw n p) := spin_bergman hp _
  have h := integral_map ht.measurable.aemeasurable
    (cf.aestronglyMeasurable (μ := Measure.map (orbit t) (bergmanLaw n p)))
  rw [ht.map_eq] at h
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  unfold f
  rw [← orbit_update,orbit_fixed]

end Helson
end
noncomputable section
namespace Helson
open Real MeasureTheory Set MvPolynomial
variable {n : ℕ} {p κ s : ℝ}

theorem radial_contract (hp : 1 < p) (hk : 1 < κ) (hs : 0 < s)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (z : ℂ) :
    let A := coordDensity p (orbitMean (polynomialDensity κ P)) j
    A (exp (-s)*z) ≤ A z := by
  letI := bergman_law_probability n hp
  letI := angle_probability hs
  let F := fun y x => orbitMean (polynomialDensity κ P) (Function.update y j x)
  have cf : Continuous F.uncurry := (orbit_cont_mean (polynomial_cont hk P)).comp (continuous_update j)
  have hm : ∀ᵐ y ∂bergmanLaw n p, y ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    filter_upwards [interior_ae n hp] with y hy
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (hy i).le
  have h := compact_avg (isCompact_closedBall _ _) hm hs F cf z (fun y => mean_slice hk hs P j y z)
  let A := coordDensity p (orbitMean (polynomialDensity κ P)) j
  change A _ ≤ ∫ t, A (turn t z) ∂angleMeasure s at h
  have e (t) : A (turn t z) = A z := mean_marginal_turn hp (polynomial_cont hk P) j z t
  simpa [e,Measure.real] using h

theorem radial_monotone (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n)
    (z u : ℂ) (hz : 0 < ‖z‖) (hu : ‖z‖ ≤ ‖u‖) (_ : ‖u‖ < 1) :
    let A := coordDensity p (orbitMean (polynomialDensity κ P)) j
    A z ≤ A u := by
  let A := coordDensity p (orbitMean (polynomialDensity κ P)) j
  have e (x : ℂ) : A x = A (‖x‖ : ℂ) := by
    have h : turn x.arg (‖x‖ : ℂ) = x := by
      rw [turn,mul_comm,Complex.norm_mul_exp_arg_mul_I]
    refine Eq.trans (congrArg A h.symm) (show A (turn x.arg (‖x‖ : ℂ)) = A (‖x‖ : ℂ) from
      mean_marginal_turn hp (polynomial_cont hk P) j _ _)
  change A z ≤ A u
  rw [e z,e u]
  rcases hu.eq_or_lt with h|h
  · rw [h]
  have hr := hz.trans h
  have ht := neg_pos.mpr (log_neg (div_pos hz hr) ((div_lt_one hr).mpr h))
  have hb := radial_contract hp hk ht P j (‖u‖ : ℂ)
  dsimp only at hb
  rw [neg_neg,exp_log (div_pos hz hr),← Complex.ofReal_mul,div_mul_cancel₀ _ hr.ne'] at hb
  exact hb

#print axioms radial_monotone

theorem radial_mass_bound (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (w : Fin n → ℂ) :
    let g := polynomialMarginal p κ P
    radialMass p (polynomialDensity κ P) g w ≤
      ∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p := by
  let q := polynomialDensity κ P
  let g := polynomialMarginal p κ P
  let A := coordDensity p (orbitMean q)
  have cm := orbit_cont_mean (polynomial_cont hk P)
  have hm := orbit_nonneg (polynomial_nonneg κ P)
  have nm := (orbit_mass hp (polynomial_cont hk P) (polynomial_nonneg κ P)).trans hn
  have ca : ∀ j, Continuous (A j) := slice_continuous hp _ cm
  have na : ∀ j z, 0 ≤ A j z := fun j z => integral_nonneg fun _ => hm _
  have ma := marginal_mass (coord_marginal hp _ cm hm nm) cm.measurable hm nm
    (fun j => (ca j).measurable) na
  have hz : ∀ᵐ z ∂bergman p, z ≠ 0 := by
    unfold bergman
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    unfold diskArea
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa using (measure_singleton (μ := (volume : Measure ℂ)) (0:ℂ))
  apply Finset.sum_le_sum
  intro j _
  have cg := poly_marginal_cont hp hk P j
  have cr : Continuous (fun z => radialTest p (g j z) z) := by
    unfold radialTest
    exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (sub_nonneg.mpr hp.le))).mul cg
  apply integral_mono_ae (disk_cont_integrable hp ((ca j).mul cr).continuousOn).restrict
    (disk_cont_integrable hp cg.continuousOn).restrict
  filter_upwards [ae_restrict_of_ae hz,ae_restrict_of_ae (disk_interior hp)] with z h0 h1
  have h := monotone_density_bound hp (na j) (ma j) (radial_monotone hp hk P j)
    (norm_pos_iff.mpr h0) h1
  change A j z * radialTest p (g j z) z ≤ g j z
  rw [radialTest,← mul_assoc]
  exact mul_le_of_le_one_left (poly_marginal_nonneg p κ P j z) h

#print axioms radial_mass_bound
end Helson
