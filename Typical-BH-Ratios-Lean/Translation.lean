import Applications
namespace TypicalBH
open Radial Torus TypicalBH.Frame MeasureTheory Real
variable {n : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]

/-- (3.32) as a pointwise bound on the torus. The event is closed even for arbitrary h. -/
theorem lemma39 (h : T n → ℂ) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    (gaussian (Coeff Λ)).real {a | ∀ w : T n,
      ‖h w + (σ : ℂ) * poly Λ (coeffs a) w‖ ≤ σ * s * √Λ.card} ≤
      (1 - exp (-(s^2))) ^ Λ.card := by
  let L := gridSize Λ
  let W : Grid n L → T n := fun z j => ⟨root L ^ (z j).val, by
    change root L ^ (z j).val ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    simp [norm_pow, (prim L).norm'_eq_one (NeZero.ne _)]⟩
  let r := scale Λ / (σ : ℂ)
  let b := fun z => r * h (W z)
  apply translatedGrid Λ hs b
  · apply IsClosed.measurableSet
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro w
    apply isClosed_le _ continuous_const
    unfold poly coeffs
    fun_prop
  · intro a ha z
    have hpos : 0 < (Λ.card:ℝ) := by
      exact_mod_cast (show 0 < Λ.card by rw [← Fintype.card_coe]; exact Fintype.card_pos)
    have he : analysisMap Λ z a + b z =
        r * (h (W z) + (σ : ℂ) * poly Λ (coeffs a) (W z)) := by
      rw [analysisMap_apply, mul_add, ← mul_assoc, show r * (σ : ℂ) = scale Λ from
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hσ.ne'), add_comm]
      rfl
    rw [he, norm_mul]
    refine (mul_le_mul_of_nonneg_left (ha (W z)) (norm_nonneg _)).trans_eq ?_
    simp only [r, scale, Fintype.card_coe, norm_div, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hσ, abs_of_pos (sqrt_pos.mpr hpos)]
    field_simp

#print axioms lemma39

/-- (3.8) on the closed unit polydisc. -/
theorem lemma34 (b : ↥Λ → ℂ) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    let E := {a : Coeff Λ | ∀ w : Fin n → Disc,
      ‖discPoly Λ b w + (σ : ℂ) * discPoly Λ (coeffs a) w‖ ≤ σ * s * √Λ.card}
    (gaussian (Coeff Λ)).real E ≤ (1 - exp (-(s^2))) ^ Λ.card ∧
      (1 - exp (-(s^2))) ^ Λ.card ≤ exp (-(Λ.card:ℝ) * exp (-(s^2))) := by
  intro E
  refine ⟨?_, Disk.exp_bound s Λ.card⟩
  refine le_trans (measureReal_mono ?_) (lemma39 Λ (poly Λ b) hσ hs)
  intro a ha w
  let v : Fin n → Disc := fun j => ⟨w j, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Circle.norm_coe _).le⟩
  exact ha v

open Filter Topology
/-- Theorem B when the large-support regime occurs only finitely often. -/
theorem theoremBModerate {d : ℕ → ℕ} (L : ∀ j, Finset (Fin (d j) → ℕ))
    [∀ j, Nonempty ↥(L j)]
    (hm : ∀ᶠ j in atTop, ((L j).card:ℝ)^(1/(j:ℝ)) < 1710) :
    Tendsto (fun j => (L j).card) atTop atTop ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j => sphereTail (L j) j ε) atTop (𝓝 0) := by
  apply theoremBFromLarge
  intro ε _
  filter_upwards [hm] with j hj
  intro D h
  exact (not_le.mpr hj h).elim
#print axioms lemma34
#print axioms theoremBModerate

/-- Arbitrarily large fixed exponential growth is allowed. -/
theorem theoremBBoundedRoots {d : ℕ → ℕ} (L : ∀ j, Finset (Fin (d j) → ℕ))
    [∀ j, Nonempty ↥(L j)] {K : ℝ}
    (hk : ∀ᶠ j in atTop, ((L j).card:ℝ)^(1/(j:ℝ)) ≤ K) :
    Tendsto (fun j => (L j).card) atTop atTop ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j => sphereTail (L j) j ε) atTop (𝓝 0) := by
  refine ⟨?_, sphereNecessity L⟩
  intro hn ε he
  let c := exp (-(2*K/ε^2))
  have ht : Tendsto (fun j => ((L j).card:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hl : Tendsto (fun j => exp (-(((L j).card:ℝ)*c))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ht.atTop_mul_const (exp_pos _)))
  have h0 := hl.const_mul 2
  rw [mul_zero] at h0
  refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ h0
  filter_upwards [hk, hn.eventually (eventually_ge_atTop 3), eventually_gt_atTop 0]
    with m hd h3 hm
  apply (moderateTail (L m) hm h3 he).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (sq_nonneg ε))))
    (by positivity)
#print axioms theoremBBoundedRoots
end TypicalBH

