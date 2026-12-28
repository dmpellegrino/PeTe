module
public import APSS_CompactContraction
public import APSS_Clipping
public import APSS_MixedRademacher
public import APSS_MatrixThresholds
public import APSS_SquareComparison

public section
open scoped BigOperators
open Set
namespace APSS

@[expose] noncomputable def radLp (m : ℕ) (f : (Fin m → Bool) → ℝ) (h : ℝ) : ℝ :=
  (radMean m (fun σ => (f σ)^h))^(1/h)

theorem radLp_mono {m : ℕ} {f g : (Fin m → Bool) → ℝ}
    {h : ℝ} (hh : 0 < h) (hf : ∀ σ, 0 ≤ f σ) (hle : ∀ σ, f σ ≤ g σ) :
    radLp m f h ≤ radLp m g h := by
  unfold radLp
  apply Real.rpow_le_rpow (radMean_nonneg _ (fun σ => Real.rpow_nonneg (hf σ) _)) _
    (by positivity)
  exact radMean_mono fun σ => Real.rpow_le_rpow (hf σ) (hle σ) hh.le

theorem radLp_const (m : ℕ) (c h : ℝ) (hc : 0 ≤ c) (hh : 0 < h) :
    radLp m (fun _ => c) h = c := by
  rw [radLp, radMean_const, ← Real.rpow_mul hc, mul_one_div_cancel hh.ne', Real.rpow_one]

theorem radLp_add_le {m : ℕ} (f g : (Fin m → Bool) → ℝ) (h : ℝ) (hh : 1 ≤ h)
    (hf : ∀ σ, 0 ≤ f σ) (hg : ∀ σ, 0 ≤ g σ) :
    radLp m (fun σ => f σ + g σ) h ≤ radLp m f h + radLp m g h := by
  let d : ℝ := (2:ℝ)^m
  have hd : 0 < d := by dsimp [d]; positivity
  have he (v : (Fin m → Bool) → ℝ) (hv : ∀ σ, 0 ≤ v σ) :
      radLp m v h = (∑ σ, (v σ)^h)^(1/h) / d^(1/h) := by
    unfold radLp radMean
    exact Real.div_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hv i) _) hd.le _
  rw [he _ (fun σ => add_nonneg (hf σ) (hg σ)), he f hf, he g hg, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hd.le _)
  exact Real.Lp_add_le_of_nonneg Finset.univ (f := f) (g := g) hh
    (fun i _ => hf i) (fun i _ => hg i)

/-- Boundedness of the signed sums on compact classes. -/
theorem signed_sup_bdd {m : ℕ} {T : Set (Fin m → ℝ)} (hc : IsCompact T)
    (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, Continuous (φ i)) (σ : Fin m → Bool) :
    BddAbove (Set.range fun t : T => ∑ i, radSign (σ i)*φ i (t.val i)) := by
  have H : Continuous (fun t : Fin m → ℝ => ∑ i, radSign (σ i)*φ i (t i)) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((hφ i).comp (continuous_apply i))
  have hb := (hc.image H).bddAbove
  apply hb.mono
  rintro _ ⟨t,rfl⟩
  exact ⟨t.val,t.property,rfl⟩

/-- The clipping-contraction step on a compact class. The residual threshold
bound is uniform in the class, and the clipped function uses exactly the
Lipschitz constant q times t^(q-1). -/
theorem clipping_contraction_bound {m : ℕ} (T : Set (Fin m → ℝ))
    (hT : IsCompact T) (hz : 0 ∈ T) (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (q h δ : ℝ) (hq : 1 ≤ q) (hh : 1 ≤ h) (hδ : 0 ≤ δ)
    (hres : ∀ x : T, ∑ i, max (|x.val i|^q-(t i)^q) 0 ≤ δ) :
    radLp m (fun σ => ⨆ x : T, ∑ i, radSign (σ i)*|x.val i|^q) h ≤
      δ + radLp m (fun σ => ⨆ x : T, ∑ i, radSign (σ i)*(q*(t i)^(q-1)*x.val i)) h := by
  classical
  letI : Nonempty T := ⟨⟨0,hz⟩⟩
  let φ : Fin m → ℝ → ℝ := fun i u => min (|u|^q) ((t i)^q)
  let L : Fin m → ℝ := fun i => q*(t i)^(q-1)
  let F : (Fin m → Bool) → ℝ := fun σ => ⨆ x : T, ∑ i, radSign (σ i)*|x.val i|^q
  let G : (Fin m → Bool) → ℝ := fun σ => ⨆ x : T, ∑ i, radSign (σ i)*φ i (x.val i)
  have hq0 : 0 < q := by linarith
  have hL (i : Fin m) : 0 ≤ L i := mul_nonneg hq0.le (Real.rpow_nonneg (ht i) _)
  have hφ0 (i : Fin m) : φ i 0 = 0 := by
    simp [φ, Real.zero_rpow hq0.ne', Real.rpow_nonneg (ht i) _]
  have hφ (i : Fin m) : Continuous (φ i) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hq0.le)).min continuous_const
  have hFbdd (σ : Fin m → Bool) := signed_sup_bdd hT
    (fun (_ : Fin m) u => |u|^q) (fun _ => continuous_abs.rpow_const fun _ => Or.inr hq0.le) σ
  have hGbdd (σ : Fin m → Bool) := signed_sup_bdd hT φ hφ σ
  have hF0 (σ : Fin m → Bool) : 0 ≤ F σ := by
    simpa [F, Real.zero_rpow hq0.ne'] using le_ciSup (hFbdd σ) (⟨0,hz⟩ : T)
  have hG0 (σ : Fin m → Bool) : 0 ≤ G σ := by
    simpa [G, hφ0] using le_ciSup (hGbdd σ) (⟨0,hz⟩ : T)
  have hpoint (σ : Fin m → Bool) : F σ ≤ δ + G σ := by
    apply ciSup_le
    intro x
    have he (i : Fin m) : |x.val i|^q-φ i (x.val i) =
        max (|x.val i|^q-(t i)^q) 0 := by
      dsimp [φ]
      by_cases H : |x.val i|^q ≤ (t i)^q
      · rw [min_eq_left H, max_eq_right (sub_nonpos.mpr H), sub_self]
      · have H' := le_of_lt (lt_of_not_ge H)
        rw [min_eq_right H', max_eq_left (sub_nonneg.mpr H')]
    have hr (i : Fin m) : 0 ≤ max (|x.val i|^q-(t i)^q) 0 := le_max_right _ _
    have hs (i : Fin m) : radSign (σ i)*(|x.val i|^q) ≤
        radSign (σ i)*φ i (x.val i) + max (|x.val i|^q-(t i)^q) 0 := by
      have hσ : radSign (σ i) ≤ 1 :=
        (le_abs_self _).trans (le_of_eq (radSign_abs _))
      have H := mul_le_mul_of_nonneg_right hσ (hr i)
      rw [← he] at H ⊢
      linarith
    have H := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hs i)
    rw [Finset.sum_add_distrib] at H
    exact H.trans (by
      have H' := le_ciSup (hGbdd σ) x
      linarith [hres x])
  have hh0 : 0 < h := by linarith
  have H := compact_rademacher_moment_contraction m T hT hz φ L h hh hL hφ0
    (fun i u v => clipped_power_lipschitz q (t i) u v hq (ht i))
  change _ ≤ δ + radLp m (fun σ => ⨆ x : T, ∑ i, radSign (σ i)*(L i*x.val i)) h
  have H' : radLp m G h ≤ radLp m (fun σ => ⨆ x : T, ∑ i, radSign (σ i)*(L i*x.val i)) h := by
    simpa [radLp, radMean, Fintype.card_fun] using H
  calc
    radLp m F h ≤ radLp m (fun σ => δ + G σ) h := radLp_mono hh0 hF0 hpoint
    _ ≤ radLp m (fun _ => δ) h + radLp m G h :=
      radLp_add_le _ _ h hh (fun _ => hδ) hG0
    _ = δ + radLp m G h := by rw [radLp_const m δ h hδ hh0]
    _ ≤ _ := add_le_add_right H' δ

#print axioms radLp_mono
#print axioms radLp_const
#print axioms radLp_add_le
#print axioms signed_sup_bdd
#print axioms clipping_contraction_bound
/-- Compactness of the finite dimensional power-sum unit ball,
using the compact cube and continuity. -/
theorem power_ball_compact (n : ℕ) (p : ℝ) (hp : 0 < p) :
    IsCompact {x : Fin n → ℝ | ∑ j, |x j|^p ≤ 1} := by
  let S : Set (Fin n → ℝ) := {x | ∑ j, |x j|^p ≤ 1}
  have hc : Continuous (fun x : Fin n → ℝ => ∑ j, |x j|^p) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).abs.rpow_const
      (fun _ => Or.inr hp.le)
  have hclosed : IsClosed S := isClosed_le hc continuous_const
  have hcompact : IsCompact (Icc (-1 : Fin n → ℝ) 1) := isCompact_Icc
  refine hcompact.of_isClosed_subset hclosed ?_
  intro x hx
  change ∑ j, |x j|^p ≤ 1 at hx
  have H (j : Fin n) : |x j| ≤ 1 := by
    have H' : |x j|^p ≤ 1 :=
      (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (abs_nonneg (x k)) p)
        (Finset.mem_univ j)).trans hx
    by_contra! h
    have h' := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) h hp
    rw [Real.one_rpow] at h'
    linarith
  exact ⟨fun j => (abs_le.mp (H j)).1, fun j => (abs_le.mp (H j)).2⟩

/-- The mixed scalar Rademacher bound in genuine norm form. -/
theorem mixed_rademacher_norm {m n : ℕ} (v : Fin m → Fin n → ℝ)
    (s h : ℝ) (hs : 0 < s) (hsh : s ≤ h) (k : ℕ) (hk : h ≤ k) :
    radLp m (fun σ => (∑ j, |∑ i, radSign (σ i)*v i j|^s)^(1/s)) h ≤
      (2*(k.factorial : ℝ)*Real.exp (1/2))^(1/h) *
        (∑ j, (∑ i, (v i j)^2)^(s/2))^(1/s) := by
  have hh : 0 < h := hs.trans_le hsh
  let C : ℝ := 2*(k.factorial : ℝ)*Real.exp (1/2)
  let D : ℝ := ∑ j, (∑ i, (v i j)^2)^(s/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
  let Z : ℝ := radMean m (fun σ => (∑ j, |∑ i, radSign (σ i)*v i j|^s)^(h/s))
  have hZ : 0 ≤ Z := radMean_nonneg _ (fun σ => Real.rpow_nonneg
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) _)
  have H : Z^(s/h) ≤ C^(s/h)*D := mixed_rademacher_linear v s h hs hsh k hk
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg hZ _) H
    (by positivity : (0:ℝ) ≤ 1/s)
  rw [← Real.rpow_mul hZ, Real.mul_rpow (Real.rpow_nonneg hC _) hD,
    ← Real.rpow_mul hC] at H'
  have he : (s/h)*(1/s) = 1/h := by field_simp
  rw [he] at H'
  change _ ≤ C^(1/h)*D^(1/s)
  unfold radLp
  change (radMean m (fun σ => ((∑ j, |∑ i, radSign (σ i)*v i j|^s)^(1/s))^h))^(1/h) ≤ _
  have hpow (σ : Fin m → Bool) :
      ((∑ j, |∑ i, radSign (σ i)*v i j|^s)^(1/s))^h =
        (∑ j, |∑ i, radSign (σ i)*v i j|^s)^(h/s) := by
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1
    ring
  simp_rw [hpow]
  exact H'

/-- Hölder's inequality gives the upper bound from duality for the signed
linear supremum over the image of the p-ball. -/
theorem signed_matrix_sup_bound {m n : ℕ} (V : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) (p s : ℝ) (hps : p.HolderConjugate s)
    (σ : Fin m → Bool) :
    let T := (fun x : Fin n → ℝ => fun i => ∑ j, V i j*x j) ''
      {x : Fin n → ℝ | ∑ j, |x j|^p ≤ 1}
    (⨆ t : T, ∑ i, radSign (σ i)*(b i*t.val i)) ≤
      (∑ j, |∑ i, radSign (σ i)*(b i*V i j)|^s)^(1/s) := by
  classical
  dsimp only
  have hp' : 0 < p := hps.left_pos
  letI : Nonempty ((fun x : Fin n → ℝ => fun i => ∑ j, V i j*x j) ''
      {x : Fin n → ℝ | ∑ j, |x j|^p ≤ 1}) :=
    ⟨⟨0, ⟨0, by simp [Real.zero_rpow hp'.ne'], by ext i; simp⟩⟩⟩
  apply ciSup_le
  intro t
  obtain ⟨x,hx,he⟩ := t.property
  have he' (i : Fin m) : t.val i = ∑ j, V i j*x j := by rw [← he]
  have hsum : (∑ i, radSign (σ i)*(b i*t.val i)) =
      ∑ j, x j*(∑ i, radSign (σ i)*(b i*V i j)) := by
    simp_rw [he', Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  have H := Real.inner_le_Lp_mul_Lq Finset.univ x
    (fun j => ∑ i, radSign (σ i)*(b i*V i j)) hps
  have hp : 0 < p := hps.left_pos
  have hn : (∑ j, |x j|^p)^(1/p) ≤ 1 := by
    have hh := Real.rpow_le_rpow
      (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (x j)) _)
      hx (by positivity : (0:ℝ) ≤ 1/p)
    simpa using hh
  exact H.trans (mul_le_of_le_one_left (Real.rpow_nonneg
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) _) hn)

/-- Uniform deterministic Rademacher estimate for the normalized matrix. D
is any upper bound on the dual square function in the homogeneous form.
The coefficient depends on exponents only. -/
theorem normalized_matrix_clipping {p q s t h : ℝ}
    (hq : 1 < q) (hqp : q < p) (hq2 : q < 2)
    (hps : p.HolderConjugate s) (hqt : q.HolderConjugate t)
    (hsh : s ≤ h) (k : ℕ) (hk : h ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (V : Fin m → Fin n → ℝ) (D : ℝ), 0 ≤ D →
      (∀ x : Fin n → ℝ, (∑ i, |∑ j, V i j*x j|^q) ≤ (∑ j, |x j|^p)^(q/p)) →
      (∀ b : Fin m → ℝ, (∑ j, (∑ i, (b i*V i j)^2)^(s/2))^(1/s) ≤
        (∑ i, |b i|^t)^(1/t)*D) →
        let T := (fun x : Fin n → ℝ => fun i => ∑ j, V i j*x j) ''
          {x : Fin n → ℝ | ∑ j, |x j|^p ≤ 1}
        radLp m (fun σ => ⨆ y : T, ∑ i, radSign (σ i)*|y.val i|^q) h ≤ 1/4+C*D := by
  classical
  obtain ⟨B,hB,hBt⟩ := uniform_matrix_thresholds p q hq.le hqp hq2
  let K : ℝ := (2*(k.factorial : ℝ)*Real.exp (1/2))^(1/h)
  let C : ℝ := K*q*B^(1/t)
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hK (by linarith)) (Real.rpow_nonneg hB _)
  refine ⟨C,hC,?_⟩
  intro m n V D hD hV hsquare
  let S : Set (Fin n → ℝ) := {x | ∑ j, |x j|^p ≤ 1}
  let f : (Fin n → ℝ) → Fin m → ℝ := fun x i => ∑ j, V i j*x j
  let T := f '' S
  have hp : 0 < p := hps.left_pos
  have hh : 1 ≤ h := hps.symm.lt.trans_le hsh |>.le
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < t := hqt.right_pos
  have hs0 : 0 < s := hps.right_pos
  have hT : IsCompact T := (power_ball_compact n p hp).image
    (continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  have hz : 0 ∈ T := ⟨0, by simp [S, Real.zero_rpow hp.ne'], by ext i; simp [f]⟩
  obtain ⟨τ,hτ,hτB,hres⟩ := hBt m n V hV
  have hres' (y : T) : ∑ i, max (|y.val i|^q-(τ i)^q) 0 ≤ 1/4 := by
    obtain ⟨x,hx,he⟩ := y.property
    rw [← he]
    exact hres x hx
  let b : Fin m → ℝ := fun i => q*(τ i)^(q-1)
  have hb0 (i : Fin m) : 0 ≤ b i := mul_nonneg hq0.le (Real.rpow_nonneg (hτ i) _)
  have he : (q-1)*t = q := hqt.sub_one_mul_conj
  have hbpow : (∑ i, |b i|^t) = q^t*(∑ i, (τ i)^q) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_of_nonneg (hb0 i)]
    dsimp [b]
    rw [Real.mul_rpow hq0.le (Real.rpow_nonneg (hτ i) _), ← Real.rpow_mul (hτ i), he]
  have hbnd : (∑ i, |b i|^t)^(1/t) ≤ q*B^(1/t) := by
    rw [hbpow, Real.mul_rpow (Real.rpow_nonneg hq0.le _)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hτ i) _),
      ← Real.rpow_mul hq0.le, mul_one_div_cancel ht0.ne', Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hτ i) _) hτB (by positivity))
      hq0.le
  have H := clipping_contraction_bound T hT hz τ hτ q h (1/4) hq.le hh (by norm_num) hres'
  let F : (Fin m → Bool) → ℝ := fun σ => ⨆ y : T, ∑ i, radSign (σ i)*(b i*y.val i)
  have hF0 (σ : Fin m → Bool) : 0 ≤ F σ := by
    have H := le_ciSup (signed_sup_bdd hT (fun i u => b i*u)
      (fun i => continuous_const.mul continuous_id) σ) (⟨0,hz⟩ : T)
    simpa [F] using H
  have Hlin := radLp_mono (by linarith : 0 < h) hF0
    (fun σ => signed_matrix_sup_bound V b p s hps σ)
  have Hmix := mixed_rademacher_norm (fun i j => b i*V i j) s h hs0 hsh k hk
  have Hbound := hsquare b
  change radLp m (fun σ => ⨆ y : T, ∑ i, radSign (σ i)*|y.val i|^q) h ≤ _
  refine H.trans (add_le_add_right ?_ _)
  change radLp m F h ≤ C*D
  calc
    _ ≤ _ := Hlin
    _ ≤ _ := Hmix
    _ ≤ K*((∑ i, |b i|^t)^(1/t)*D) := mul_le_mul_of_nonneg_left Hbound hK
    _ ≤ K*((q*B^(1/t))*D) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbnd hD) hK
    _ = C*D := by dsimp [C]; ring

#print axioms power_ball_compact
#print axioms mixed_rademacher_norm
#print axioms signed_matrix_sup_bound
#print axioms normalized_matrix_clipping
/-- Final scalar absorption after the Rademacher and Hölder estimates.
The leading coefficient is exactly 2^(1/q), as in V68. -/
theorem scalar_absorption (U A C D q : ℝ) (hq : 1 ≤ q)
    (_hU : 0 ≤ U) (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbound : U^q ≤ A^q + (1/2)*U^q + C*U^(q-1)*D) :
    U ≤ 2^(1/q)*A + 2*C*D := by
  let M : ℝ := 2^(1/q)*A
  have hq0 : 0 < q := by linarith
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hA
  change U ≤ M + 2*C*D
  by_cases hm : U ≤ M
  · exact hm.trans (le_add_of_nonneg_right (by positivity))
  have hm' : M < U := lt_of_not_ge hm
  have hU' : 0 < U := hM.trans_lt hm'
  let W : ℝ := U^(q-1)
  have hW : 0 < W := Real.rpow_pos_of_pos hU' _
  have hUw : U^q = U*W := by
    calc
      _ = U^(1+(q-1)) := by congr 1; ring
      _ = U*W := by rw [Real.rpow_add hU', Real.rpow_one]
  have hMp : M^q = 2*A^q := by
    dsimp [M]
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hA,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hMW : M^q ≤ M*W := by
    by_cases hzero : M = 0
    · simp [hzero,Real.zero_rpow hq0.ne']
    · have hMp' : 0 < M := lt_of_le_of_ne hM (Ne.symm hzero)
      calc
        _ = M^(1+(q-1)) := by congr 1; ring
        _ = M*M^(q-1) := by rw [Real.rpow_add hMp', Real.rpow_one]
        _ ≤ M*W := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM hm'.le (by linarith)) hM
  rw [hMp] at hMW
  rw [hUw] at hbound
  have H : U*W ≤ (M+2*C*D)*W := by
    nlinarith
  exact (mul_le_mul_iff_left₀ hW).mp H

#print axioms scalar_absorption

/-- The q = 1 endpoint needs no thresholds. This is V68's (radone)
for a finite domain exponent and a given dual square bound D. -/
theorem matrix_rademacher_qone {m n : ℕ} (V : Fin m → Fin n → ℝ)
    (p s h : ℝ) (hps : p.HolderConjugate s) (hsh : s ≤ h)
    (k : ℕ) (hk : h ≤ k) :
    let T := (fun x : Fin n → ℝ => fun i => ∑ j, V i j*x j) ''
      {x : Fin n → ℝ | ∑ j, |x j|^p ≤ 1}
    radLp m (fun σ => ⨆ y : T, ∑ i, radSign (σ i)*|y.val i|) h ≤
      (2*(k.factorial : ℝ)*Real.exp (1/2))^(1/h) *
        (∑ j, (∑ i, (V i j)^2)^(s/2))^(1/s) := by
  classical
  dsimp only
  let S : Set (Fin n → ℝ) := {x | ∑ j, |x j|^p ≤ 1}
  let f : (Fin n → ℝ) → Fin m → ℝ := fun x i => ∑ j, V i j*x j
  let T := f '' S
  change radLp m (fun σ => ⨆ y : T, ∑ i, radSign (σ i)*|y.val i|) h ≤ _
  have hp : 0 < p := hps.left_pos
  have hs : 0 < s := hps.right_pos
  have hh : 1 ≤ h := hps.symm.lt.trans_le hsh |>.le
  have hT : IsCompact T := (power_ball_compact n p hp).image
    (continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  have hz : 0 ∈ T := ⟨0, by simp [S, Real.zero_rpow hp.ne'], by ext i; simp [f]⟩
  let φ : Fin m → ℝ → ℝ := fun _ u => |u|
  let L : Fin m → ℝ := fun _ => 1
  have H := compact_rademacher_moment_contraction m T hT hz φ L h hh
    (fun _ => by norm_num) (fun _ => abs_zero)
    (fun i u v => by simpa [φ,L] using abs_abs_sub_abs_le_abs_sub u v)
  have H' : radLp m (fun σ => ⨆ y : T, ∑ i, radSign (σ i)*|y.val i|) h ≤
      radLp m (fun σ => ⨆ y : T, ∑ i, radSign (σ i)*y.val i) h := by
    simpa [radLp,radMean,Fintype.card_fun,φ,L] using H
  have hG0 (σ : Fin m → Bool) : 0 ≤ ⨆ y : T, ∑ i, radSign (σ i)*y.val i := by
    simpa using le_ciSup (signed_sup_bdd hT (fun _ u => u)
      (fun _ => continuous_id) σ) (⟨0,hz⟩ : T)
  have Hlin := radLp_mono (by linarith : 0 < h) hG0
    (fun σ => by simpa only [one_mul] using signed_matrix_sup_bound V (fun _ => 1) p s hps σ)
  exact H'.trans (Hlin.trans (mixed_rademacher_norm V s h hs hsh k hk))

#print axioms matrix_rademacher_qone
/-- Scaling the finite Rademacher moment by a nonnegative constant. -/
theorem radLp_scale {m : ℕ} (c h : ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (f : (Fin m → Bool) → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    radLp m (fun σ => c*f σ) h = c*radLp m f h := by
  unfold radLp
  simp_rw [Real.mul_rpow hc (hf _)]
  rw [radMean_mul, Real.mul_rpow (Real.rpow_nonneg hc _) (radMean_nonneg _ fun σ =>
    Real.rpow_nonneg (hf σ) _), ← Real.rpow_mul hc, mul_one_div_cancel hh.ne', Real.rpow_one]

/-- The deterministic Rademacher estimate (rad) in unnormalized form. -/
theorem matrix_clipping_scaled {p q s t h : ℝ}
    (hq : 1 < q) (hqp : q < p) (hq2 : q < 2)
    (hps : p.HolderConjugate s) (hqt : q.HolderConjugate t)
    (hsh : s ≤ h) (k : ℕ) (hk : h ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (V : Fin m → Fin n → ℝ) (M D : ℝ),
      0 < M → 0 ≤ D →
      (∀ x : Fin n → ℝ, (∑ i, |∑ j, V i j*x j|^q) ≤ M^q*(∑ j, |x j|^p)^(q/p)) →
      (∀ b : Fin m → ℝ, (∑ j, (∑ i, (b i*V i j)^2)^(s/2))^(1/s) ≤
        (∑ i, |b i|^t)^(1/t)*D) →
      let T := (fun x : Fin n → ℝ => fun i => ∑ j, V i j*x j) ''
        {x : Fin n → ℝ | ∑ j, |x j|^p ≤ 1}
      radLp m (fun σ => ⨆ y : T, ∑ i, radSign (σ i)*|y.val i|^q) h ≤
        (1/4)*M^q + C*M^(q-1)*D := by
  classical
  obtain ⟨C,hC,H⟩ := normalized_matrix_clipping hq hqp hq2 hps hqt hsh k hk
  refine ⟨C,hC,?_⟩
  intro m n V M D hM hD hV hsq
  let W : Fin m → Fin n → ℝ := fun i j => V i j/M
  have hq0 : 0 < q := by linarith
  have hp : 0 < p := hps.left_pos
  have hs : 0 < s := hps.right_pos
  have hh : 0 < h := hs.trans_le hsh
  have hMp : 0 < M^q := Real.rpow_pos_of_pos hM _
  have hnorm (x : Fin n → ℝ) (i : Fin m) :
      (∑ j, W i j*x j) = (∑ j, V i j*x j)/M := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [W]
    ring
  have hW (x : Fin n → ℝ) :
      (∑ i, |∑ j, W i j*x j|^q) ≤ (∑ j, |x j|^p)^(q/p) := by
    simp_rw [hnorm, abs_div, abs_of_pos hM, Real.div_rpow (abs_nonneg _) hM.le]
    rw [← Finset.sum_div, div_le_iff₀ hMp]
    exact (hV x).trans_eq (mul_comm _ _)
  have hsqW (b : Fin m → ℝ) :
      (∑ j, (∑ i, (b i*W i j)^2)^(s/2))^(1/s) ≤
        (∑ i, |b i|^t)^(1/t)*(D/M) := by
    have he (j : Fin n) :
        (∑ i, (b i*W i j)^2) = (∑ i, (b i*V i j)^2)/M^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [W]
      ring
    simp_rw [he, Real.div_rpow (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg M)]
    rw [← Finset.sum_div, Real.div_rpow
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) _) (Real.rpow_nonneg (sq_nonneg M) _)]
    have he' : ((M^2)^(s/2))^(1/s) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le]
      convert Real.rpow_one M using 1
      field_simp [hs.ne']
      norm_num
    rw [he']
    exact (div_le_div_of_nonneg_right (hsq b) hM.le).trans_eq (mul_div_assoc _ _ _)
  let S : Set (Fin n → ℝ) := {x | ∑ j, |x j|^p ≤ 1}
  let f (Z : Fin m → Fin n → ℝ) : (Fin n → ℝ) → Fin m → ℝ := fun x i => ∑ j, Z i j*x j
  let T := f V '' S
  let T' := f W '' S
  have hTV : IsCompact T := (power_ball_compact n p hp).image
    (continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  have hTW : IsCompact T' := (power_ball_compact n p hp).image
    (continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  have hzero : 0 ∈ T := ⟨0, by simp [S, Real.zero_rpow hp.ne'], by ext i; simp [f]⟩
  have hzero' : 0 ∈ T' := ⟨0, by simp [S, Real.zero_rpow hp.ne'], by ext i; simp [f]⟩
  let F (σ : Fin m → Bool) := ⨆ y : T, ∑ i, radSign (σ i)*|y.val i|^q
  let G (σ : Fin m → Bool) := ⨆ y : T', ∑ i, radSign (σ i)*|y.val i|^q
  have hFb (σ : Fin m → Bool) := signed_sup_bdd hTV (fun _ u => |u|^q)
    (fun _ => continuous_abs.rpow_const fun _ => Or.inr hq0.le) σ
  have hGb (σ : Fin m → Bool) := signed_sup_bdd hTW (fun _ u => |u|^q)
    (fun _ => continuous_abs.rpow_const fun _ => Or.inr hq0.le) σ
  have hG0 (σ : Fin m → Bool) : 0 ≤ G σ := by
    simpa [G, Real.zero_rpow hq0.ne'] using le_ciSup (hGb σ) (⟨0,hzero'⟩ : T')
  have hFS (σ : Fin m → Bool) : F σ ≤ M^q*G σ := by
    letI : Nonempty T := ⟨⟨0,hzero⟩⟩
    apply ciSup_le
    intro y
    obtain ⟨x,hx,he⟩ := y.property
    let z : T' := ⟨f W x, ⟨x,hx,rfl⟩⟩
    have hpoint (i : Fin m) : y.val i = M*z.val i := by
      rw [← he]
      change (∑ j, V i j*x j) = M*(∑ j, W i j*x j)
      rw [hnorm]
      field_simp
    have H' := le_ciSup (hGb σ) z
    have he' : (∑ i, radSign (σ i)*|y.val i|^q) =
        M^q*(∑ i, radSign (σ i)*|z.val i|^q) := by
      simp_rw [hpoint, abs_mul, abs_of_pos hM, Real.mul_rpow hM.le (abs_nonneg _)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he']
    exact mul_le_mul_of_nonneg_left H' hMp.le
  have hF0 (σ : Fin m → Bool) : 0 ≤ F σ := by
    simpa [F, Real.zero_rpow hq0.ne'] using le_ciSup (hFb σ) (⟨0,hzero⟩ : T)
  have H' := H m n W (D/M) (div_nonneg hD hM.le) hW hsqW
  change radLp m G h ≤ 1/4+C*(D/M) at H'
  change radLp m F h ≤ _
  calc
    _ ≤ radLp m (fun σ => M^q*G σ) h := radLp_mono hh hF0 hFS
    _ = M^q*radLp m G h := radLp_scale _ _ hMp.le hh G hG0
    _ ≤ M^q*(1/4+C*(D/M)) := mul_le_mul_of_nonneg_left H' hMp.le
    _ = _ := by rw [Real.rpow_sub_one hM.ne']; ring

#print axioms radLp_scale
#print axioms matrix_clipping_scaled
end APSS
