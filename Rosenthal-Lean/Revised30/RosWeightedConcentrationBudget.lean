import RosWeightedLindeberg
open Finset
namespace RosWeighted
noncomputable section

theorem exposure_square_budget (N : ℕ) (a : ℕ → ℝ) (M L : ℝ)
    (hM : 0 < M) (hL : 0 ≤ L) (hbudget : ∑ n ∈ range N, (a n)^2 ≤ M) :
    ∑ n ∈ range N, (4*a n*L/M)^2 ≤ 16*L^2/M := by
  calc
    _ = (16*L^2/M^2)*(∑ n ∈ range N, (a n)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      rw [div_pow]
      ring
    _ ≤ (16*L^2/M^2)*M := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by field_simp <;> ring

variable {Ω Lb : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype Lb] [DecidableEq Lb]

/-- Concentration at the precise V48 exponential scale, conditional on
the finite exposure coupling. -/
theorem sampling_concentration_scale (N : ℕ) (label : ℕ → Ω → Lb)
    (f : Ω → ℝ) (a : ℕ → ℝ) (M L r : ℝ)
    (hM : 0 < M) (hL : 0 < L) (hr : 0 < r) (ha : ∀ n, 0 ≤ a n)
    (hfirst : ∀ x y, label 0 x = label 0 y)
    (hlast : ∀ x y, label N x = label N y → f x = f y)
    (href : ∀ n x y, label (n+1) x = label (n+1) y → label n x = label n y)
    (hcouple : ∀ n x y, label n x = label n y → ∃ e : Ω ≃ Ω,
      (univ.filter fun z => label (n+1) z = label (n+1) x).map e.toEmbedding =
        univ.filter (fun z => label (n+1) z = label (n+1) y) ∧
      ∀ z, label (n+1) z = label (n+1) x → |f z-f (e z)| ≤ 4*a n*L/M)
    (hbudget : ∑ n ∈ range N, (a n)^2 ≤ M) :
    RosUnion.mass (univ.filter fun x => r ≤ |f x-(∑ y : Ω, f y)/(Fintype.card Ω:ℝ)|) ≤
      2*Real.exp (-M*r^2/(32*L^2)) := by
  have hB : 0 < 16*L^2/M := by positivity
  have h := finite_coupled_exposure N label f (fun n => 4*a n*L/M)
    hfirst hlast href (fun n => div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ha n)) hL.le) hM.le) hcouple (16*L^2/M) r hB hr
      (exposure_square_budget N a M L hM hL.le hbudget)
  have he : -r^2/(2*(16*L^2/M)) = -M*r^2/(32*L^2) := by
    field_simp <;> ring
  rwa [he] at h

theorem repeated_copy_square_mass {M J : ℕ} {l : Fin J → ℕ}
    (hM : 0 < M) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
    (g : (j : Fin J) → Fin (l j) → ℝ) :
    (∑ j, ∑ s : Fin M, (g j (q j s))^2) = (M:ℝ)*powerMoment 2 g := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  unfold powerMoment
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := balanced_mean hM (hl j) (hd j) (q j) (hq j) (fun x => (g j x)^2)
  rw [div_eq_iff hM0.ne'] at h
  simpa only [mul_comm,Real.rpow_two] using h

#print axioms sampling_concentration_scale
#print axioms repeated_copy_square_mass
end
end RosWeighted
