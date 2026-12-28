module
public import APSS_NetGrid
public import APSS_Nets
public import Mathlib.Tactic.Positivity
public section
open scoped BigOperators
namespace APSS

/-- Half-grid bound for any real-valued functional satisfying the linear splitting
identity.  The upper-boundedness assumption pertains to its unit-ball values. -/
theorem lp_grid_half_abs_bound {d N : ℕ} (hdN : d ≤ N) (hN : 0 < N)
    (p : ℝ) (hp : 1 ≤ p) (f : (Fin d → ℝ) → ℝ) (M : ℝ)
    (hsplit : ∀ x z, f x = f z + (1/2:ℝ)*f (fun j => 2*(x j-z j)))
    (hbounded : ∃ C, ∀ x : Fin d → ℝ, (∑ j, |x j|^p) ≤ 1 → |f x| ≤ C)
    (hgrid : ∀ k : Fin d → ℤ, (∀ j, |(k j:ℝ)| ≤ 2*(N:ℝ)) →
      (∑ j, |(k j:ℝ)/(2*(N:ℝ))|^p) ≤ 1 →
      |f (fun j => (k j:ℝ)/(2*(N:ℝ)))| ≤ M) :
    ∀ x : Fin d → ℝ, (∑ j, |x j|^p) ≤ 1 → |f x| ≤ 2*M := by
  intro x hx
  let B : Set (Fin d → ℝ) := { x | (∑ j, |x j|^p) ≤ 1 }
  let S : Set ℝ := (fun x => |f x|) '' B
  obtain ⟨C,hC⟩ := hbounded
  have hbd : BddAbove S := ⟨C, by rintro _ ⟨z,hz,rfl⟩; exact hC z hz⟩
  have hne : S.Nonempty := ⟨|f x|,⟨x,hx,rfl⟩⟩
  have hh : sSup S ≤ M+(1/2:ℝ)*sSup S := by
    apply csSup_le hne
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨k,hk,hkball,hkerr⟩ := exists_lp_half_grid hdN hN p hp w hw
    change |f w| ≤ M + (1/2:ℝ)*sSup S
    rw [hsplit w (fun j => (k j:ℝ)/(2*(N:ℝ)))]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    have herr : |f (fun j => 2*(w j-(k j:ℝ)/(2*(N:ℝ))))| ≤ sSup S :=
      le_csSup hbd ⟨_,hkerr,rfl⟩
    linarith [hgrid k hk hkball]
  have hxs := le_csSup hbd (show |f x| ∈ S from ⟨x,hx,rfl⟩)
  linarith

/-- Every coordinate of a real-power unit ball has modulus at most one. -/
theorem lp_ball_coord_le_one {d : ℕ} (p : ℝ) (hp : 0 < p)
    (x : Fin d → ℝ) (hx : ∑ j, |x j|^p ≤ 1) (j : Fin d) : |x j| ≤ 1 := by
  have hj := (Finset.single_le_sum (f := fun i => |x i|^p)
    (fun i _ => Real.rpow_nonneg (abs_nonneg (x i)) p) (Finset.mem_univ j)).trans hx
  by_contra! hh
  have h := Real.rpow_lt_rpow (show (0:ℝ) ≤ 1 by norm_num) hh hp
  rw [Real.one_rpow] at h
  exact (not_lt_of_ge hj) h

/-- Matrix bilinear form in coordinate notation. -/
noncomputable def gridBilinear {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x j * y i

/-- A coarse finite-dimensional bound, used only for existence of the suprema. -/
theorem gridBilinear_bound {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hx : ∀ j, |x j| ≤ 1)
    (hy : ∀ i, |y i| ≤ 1) : |gridBilinear A x y| ≤ ∑ i, ∑ j, |A i j| := by
  unfold gridBilinear
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  simp only [abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hy i)).trans (mul_le_of_le_one_right (abs_nonneg _) (hx j))

/-- Inequality (grid), in the bilinear power-sum formulation: the maximum over
pairs of lattice vectors controls every pair of real unit-ball vectors with factor 4.
The grid bound M is any bound on the indicated finite family of pairs. -/
theorem bilinear_lp_grid_bound {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (hN : 0 < N)
    (p v : ℝ) (hp : 1 ≤ p) (hv : 1 ≤ v)
    (A : Fin m → Fin n → ℝ) (M : ℝ)
    (hgrid : ∀ (k : Fin n → ℤ) (l : Fin m → ℤ),
      (∀ j, |(k j:ℝ)| ≤ 2*(N:ℝ)) → (∀ i, |(l i:ℝ)| ≤ 2*(N:ℝ)) →
      (∑ j, |(k j:ℝ)/(2*(N:ℝ))|^p) ≤ 1 →
      (∑ i, |(l i:ℝ)/(2*(N:ℝ))|^v) ≤ 1 →
      |gridBilinear A (fun j => (k j:ℝ)/(2*(N:ℝ))) (fun i => (l i:ℝ)/(2*(N:ℝ)))| ≤ M) :
    ∀ (x : Fin n → ℝ) (y : Fin m → ℝ), (∑ j, |x j|^p) ≤ 1 →
      (∑ i, |y i|^v) ≤ 1 → |gridBilinear A x y| ≤ 4*M := by
  intro x y hx hy
  have hyb := lp_ball_coord_le_one v (by linarith : 0 < v) y hy
  have hsplit_x (x z : Fin n → ℝ) : gridBilinear A x y = gridBilinear A z y +
      (1/2:ℝ)*gridBilinear A (fun j => 2*(x j-z j)) y := by
    unfold gridBilinear
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb (k : Fin n → ℤ) (hk : ∀ j, |(k j:ℝ)| ≤ 2*(N:ℝ))
      (hkball : (∑ j, |(k j:ℝ)/(2*(N:ℝ))|^p) ≤ 1) :
      |gridBilinear A (fun j => (k j:ℝ)/(2*(N:ℝ))) y| ≤ 2*M := by
    let x₀ : Fin n → ℝ := fun j => (k j:ℝ)/(2*(N:ℝ))
    apply lp_grid_half_abs_bound hm hN v hv (gridBilinear A x₀) M _ _ _ y hy
    · intro y z
      unfold gridBilinear
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · refine ⟨∑ i, ∑ j, |A i j|, fun z hz => gridBilinear_bound A x₀ z ?_ ?_⟩
      · exact lp_ball_coord_le_one p (by linarith) x₀ hkball
      · exact lp_ball_coord_le_one v (by linarith) z hz
    · intro l hl hlball
      exact hgrid k l hk hl hkball hlball
  have hh := lp_grid_half_abs_bound hn hN p hp (fun x => gridBilinear A x y) (2*M)
    hsplit_x ⟨∑ i, ∑ j, |A i j|, fun z hz => gridBilinear_bound A z y
      (lp_ball_coord_le_one p (by linarith) z hz) hyb⟩ hb x hx
  linarith

end APSS

#print axioms APSS.lp_grid_half_abs_bound
#print axioms APSS.lp_ball_coord_le_one
#print axioms APSS.gridBilinear_bound
#print axioms APSS.bilinear_lp_grid_bound
