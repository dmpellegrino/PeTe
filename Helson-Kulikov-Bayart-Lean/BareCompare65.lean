import Bare65
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Filter Topology Set
variable {n : ℕ} {r a b L : ℝ}

theorem bare_compare65 (hr : 1 ≤ r) (hb : 1 < b) (hba : b ≤ a) (he : r*a = 2)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0)
    (hd : ∀ p, 1 < p → HasDerivAt (bareMass65 r P)
      (bareSlope65 p (r*p) P (bareMass65 r P p)) p) :
    bareMass65 r P a ≤ (bareMass65 r P b)^(2/(r*b)) := by
  have hr0 : 0 < r := by linarith
  let F := bareMass65 r P
  let G := fun p => log (F p)/(r*p)
  have pos (p : ℝ) (hp : 1 < p) : 0 < F p :=
    mass_pos63 hp (hp.trans_le (le_mul_of_one_le_left (by linarith) hr)) P hP
  have step (p : ℝ) (h : p ∈ Icc b a) : ∃ e, HasDerivAt G e p ∧ e ≤ 0 := by
    have hp := hb.trans_le h.1
    have hp0 : 0 < p := by linarith
    have hk := hp.trans_le (le_mul_of_one_le_left hp0.le hr)
    have hu := (mul_le_mul_of_nonneg_left h.2 hr0.le).trans he.le
    have hz := pos p hp
    have hn : ∫ y, polynomialDensity (r*p) P y ∂bergmanLaw n p = F p := rfl
    have hD := disk_joint hp hk hu _ (normPoly61_mass hp hk P hn)
    rw [show polynomialDensity (r*p) (normPoly61 (r*p) (F p) P) =
      (fun y => polynomialDensity (r*p) P y/F p) from funext (normPoly61_density hk hz P)] at hD
    have e := entropy63 hp hk P (F p) hn hz
    have df : HasDerivAt F (bareSlope65 p (r*p) P (F p)) p := hd p hp
    refine ⟨_, (df.log hz.ne').div ((hasDerivAt_id' p).const_mul r) (by positivity),?_⟩
    unfold bareSlope65
    rw [e]
    generalize jointDeficit p (fun y => polynomialDensity (r*p) P y / F p) = D at *
    refine le_trans (b := -D/(r*p^2)) ?_ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    apply le_of_eq
    field_simp
    ring
  have mg : AntitoneOn G (Icc b a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro p hp
      obtain ⟨e,he,_⟩ := step p hp
      exact he.continuousAt.continuousWithinAt
    · intro p hp
      obtain ⟨e,he,_⟩ := step p (interior_subset hp)
      exact he.differentiableAt.differentiableWithinAt
    · intro p hp
      obtain ⟨e,he,hn⟩ := step p (interior_subset hp)
      rwa [he.deriv]
  have h := mg (left_mem_Icc.mpr hba) (right_mem_Icc.mpr hba) hba
  unfold G at h
  rw [he] at h
  apply (log_le_log_iff (pos a (hb.trans_le hba)) (rpow_pos_of_pos (pos b hb) _)).mp
  rw [log_rpow (pos b hb),div_mul_eq_mul_div]
  change log (F a) ≤ 2 * log (F b) / (r*b)
  rw [mul_div_assoc]; linarith only [h]
#print axioms bare_compare65
end Helson
