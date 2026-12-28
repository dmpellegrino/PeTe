import RosComplex
import Mathlib.Analysis.MeanInequalitiesPow
open scoped ENNReal
open RosComplex
namespace RosReverse
noncomputable section
variable {n m : ℕ} (p : ℝ≥0∞)

def embed : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) where
  toFun x i := x i
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Complex.real_smul]

def splitRI : (Fin m → ℂ) →ₗ[ℝ] (Fin (m+m) → ℝ) where
  toFun z := Fin.append (R z) (J z)
  map_add' x y := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [Pi.add_apply, Pi.smul_apply, RingHom.id_apply, Fin.append_left, Fin.append_right] <;> simp [R, J]
  map_smul' c x := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [Pi.add_apply, Pi.smul_apply, RingHom.id_apply, Fin.append_left, Fin.append_right] <;> simp [R, J, Complex.real_smul]

lemma coord {q : ℝ} (hq : 2 ≤ q) (z : ℂ) :
    ‖z.re‖ ^ q + ‖z.im‖ ^ q ≤ ‖z‖ ^ q ∧
    ‖z‖ ^ q ≤ (2:ℝ) ^ (q/2-1) * (‖z.re‖ ^ q + ‖z.im‖ ^ q) := by
  have f (x : ℝ) (hx : 0 ≤ x) : x ^ q = (x ^ (2:ℕ)) ^ (q/2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx, show 2*(q/2) = q by ring]
  rw [f _ (norm_nonneg z.re), f _ (norm_nonneg z.im), f _ (norm_nonneg z)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm,
    Complex.normSq_apply, ← sq, ← sq]
  have he : 1 ≤ q/2 := by linarith
  refine ⟨Real.add_rpow_le_rpow_add (sq_nonneg _) (sq_nonneg _) he, ?_⟩
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨z.re^2,sq_nonneg _⟩ ⟨z.im^2,sq_nonneg _⟩ he
  exact_mod_cast h

lemma lp_embed (hp : 0 < p.toReal) (x : Fin n → ℝ) : lp p (embed x) = lp p x := by
  apply le_antisymm <;> apply lp_mono p hp <;> intro i <;> simp [embed]

lemma split_sum (z : Fin m → ℂ) :
    (∑ i, ‖splitRI z i‖ ^ p.toReal) =
    ∑ i, (‖(z i).re‖ ^ p.toReal + ‖(z i).im‖ ^ p.toReal) := by
  rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  simp only [splitRI, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Fin.append_right]
  rfl

lemma split_bounds (hp : 2 ≤ p.toReal) (z : Fin m → ℂ) :
    (2 : ℝ) ^ (-(1/2 - 1/p.toReal)) * lp p z ≤ lp p (splitRI z) ∧
    lp p (splitRI z) ≤ lp p z := by
  have ht : 0 < p.toReal := by linarith
  have h := fun i => coord hp (z i)
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
  rw [← split_sum] at s
  rw [← Finset.mul_sum, ← split_sum] at t
  have nz (k : ℕ) {K : Type} [NormedAddCommGroup K] (v : Fin k → K) :
      0 ≤ ∑ i, ‖v i‖ ^ p.toReal :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  have he := one_div_nonneg.mpr ht.le
  have u := Real.rpow_le_rpow (nz _ z) t he
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (nz _ _),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    show (p.toReal/2-1)*(1/p.toReal) = 1/2 - 1/p.toReal by field_simp] at u
  unfold lp
  rw [PiLp.norm_eq_sum ht, PiLp.norm_eq_sum ht, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)]
  exact ⟨u, Real.rpow_le_rpow (nz _ _) s he⟩

def restrictSplit (T : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (m+m) → ℝ) :=
  splitRI.comp ((T.restrictScalars ℝ).comp embed)

theorem reverse_transfer (hp : 2 ≤ p.toReal) {w a b : ℝ}
    (T : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (h : ∀ z, a * ros p w z ≤ lp p (T z) ∧ lp p (T z) ≤ b * ros p w z)
    (x : Fin n → ℝ) :
    (2 : ℝ) ^ (-(1/2 - 1/p.toReal)) * a * ros p w x ≤ lp p (restrictSplit T x) ∧
    lp p (restrictSplit T x) ≤ b * ros p w x := by
  have he : ros p w (embed x) = ros p w x := by
    unfold ros
    rw [lp_embed p (by linarith), lp_embed 2 (by simp)]
  have hx := h (embed x)
  rw [he] at hx
  obtain ⟨u,v⟩ := split_bounds p hp (T (embed x))
  rw [mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hx.1
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)).trans u, v.trans hx.2⟩

#print axioms reverse_transfer
end
end RosReverse
