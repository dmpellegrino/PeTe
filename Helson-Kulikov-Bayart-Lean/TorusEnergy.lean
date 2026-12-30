import RejectionKL
noncomputable section
namespace Helson
open Real MeasureTheory UnitAddTorus
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
variable {n : ℕ}
abbrev AngleL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))
abbrev Mode (n : ℕ) := Fin n → ℤ
def damping (s : ℝ) (k : ℤ) := 1-exp (-s*|(k : ℝ)|)
def jointDamping (s : ℝ) (k : Mode n) := 1-exp (-s*∑ j, |(k j : ℝ)|)
def bandEnergy (s : ℝ) (j : Fin n) (B : AngleL2 n) :=
  ∑' k : Mode n, damping s (k j)*‖mFourierCoeff B k‖^2
def torusEnergy (s : ℝ) (B : AngleL2 n) :=
  ∑' k : Mode n, jointDamping s k*‖mFourierCoeff B k‖^2

theorem damping_bounds {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    0 ≤ damping s k ∧ damping s k ≤ 1 ∧ damping s k ≤ s*|(k : ℝ)| := by
  have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (abs_nonneg (k:ℝ))
  unfold damping
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr h),sub_le_self _ (exp_pos _).le,
    by linarith [add_one_le_exp (-s*|(k:ℝ)|)]⟩

theorem damping_sum {s : ℝ} (hs : 0 ≤ s) (k : Mode n) :
    0 ≤ jointDamping s k ∧ jointDamping s k ≤ 1 ∧
    jointDamping s k ≤ ∑ j, damping s (k j) := by
  have h (S : Finset (Fin n)) : -s*(∑ j ∈ S, |(k j : ℝ)|) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (h _)),sub_le_self _ (exp_pos _).le,?_⟩
  unfold jointDamping
  generalize (Finset.univ : Finset (Fin n)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,mul_add,exp_add]
    have hm := mul_nonneg (damping_bounds hs (k i)).1 (sub_nonneg.mpr (exp_le_one_iff.mpr (h S)))
    unfold damping at hm ⊢
    unfold damping at ih
    linarith

theorem spectral_sum {d : Mode n → ℝ} (hd : ∀ k, 0 ≤ d k ∧ d k ≤ 1) (B : AngleL2 n) :
    Summable (fun k => d k*‖mFourierCoeff B k‖^2) ∧
    (∑' k, d k*‖mFourierCoeff B k‖^2) ≤ ∫ x, ‖B x‖^2 := by
  have h := hasSum_sq_mFourierCoeff (d := Fin n) B
  have hb (k : Mode n) := mul_le_of_le_one_left (sq_nonneg ‖mFourierCoeff B k‖) (hd k).2
  have ht := Summable.of_nonneg_of_le (fun k => mul_nonneg (hd k).1 (sq_nonneg _)) hb h.summable
  exact ⟨ht,hasSum_le hb ht.hasSum h⟩

theorem torus_difference {s : ℝ} (hs : 0 ≤ s) (B : AngleL2 n) :
    torusEnergy s B ≤ min (∫ x, ‖B x‖^2) (∑ j, bandEnergy s j B) := by
  have h := spectral_sum (d := jointDamping s) (fun k =>
    ⟨(damping_sum hs k).1,(damping_sum hs k).2.1⟩) B
  have hj (j : Fin n) : HasSum (fun k : Mode n => damping s (k j)*‖mFourierCoeff B k‖^2)
      (bandEnergy s j B) :=
    (spectral_sum (d := fun k => damping s (k j)) (fun k =>
      ⟨(damping_bounds hs _).1,(damping_bounds hs _).2.1⟩) B).1.hasSum
  refine le_min h.2 (hasSum_le ?_ h.1.hasSum (hasSum_sum (s := Finset.univ) (fun j _ => hj j)))
  intro k
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (damping_sum hs k).2.2 (sq_nonneg _)

#print axioms torus_difference

theorem split_scalar {d : ℝ} (hd : 0 < d) (x y : ℂ) :
    ‖x‖^2 ≤ (1+d)*‖x-y‖^2 + (1+d⁻¹)*‖y‖^2 := by
  have h := norm_add_le (x-y) y
  rw [sub_add_cancel] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  apply le_of_mul_le_mul_left _ hd
  have he : d*((1+d⁻¹)*‖y‖^2) = (d+1)*‖y‖^2 := by
    rw [← mul_assoc,mul_add,mul_one,mul_inv_cancel₀ hd.ne']
  rw [mul_add d _ ((1+d⁻¹)*‖y‖^2),he]
  linarith [sq_nonneg (d*‖x-y‖-‖y‖)]

theorem torus_split {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (G P : AngleL2 n) :
    torusEnergy s G ≤ (1+d)*(∫ x, ‖(G-P : AngleL2 n) x‖^2) +
      (1+d⁻¹)*(∑ j, bandEnergy s j P) := by
  have h (B : AngleL2 n) := (spectral_sum (d := jointDamping s) (fun k =>
    ⟨(damping_sum hs k).1,(damping_sum hs k).2.1⟩) B).1.hasSum
  have h1 : 0 ≤ 1+d := by positivity
  have h2 : 0 ≤ 1+d⁻¹ := by positivity
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (le_trans (torus_difference hs (G-P)) (min_le_left _ _)) h1)
    (mul_le_mul_of_nonneg_left (le_trans (torus_difference hs P) (min_le_right _ _)) h2))
  refine hasSum_le ?_ (h G) (((h (G-P)).mul_left (1+d)).add ((h P).mul_left (1+d⁻¹)))
  intro k
  have he : mFourierCoeff (G-P : AngleL2 n) k = mFourierCoeff G k - mFourierCoeff P k := by
    rw [← mFourierBasis_repr (d := Fin n),← mFourierBasis_repr (d := Fin n),← mFourierBasis_repr (d := Fin n),map_sub]
    rfl
  simp only [Pi.add_apply,he]
  linarith only [mul_le_mul_of_nonneg_left (split_scalar hd (mFourierCoeff G k) (mFourierCoeff P k))
    (damping_sum hs k).1]

#print axioms torus_split
end Helson
