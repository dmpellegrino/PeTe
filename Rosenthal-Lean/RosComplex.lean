import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped ENNReal
noncomputable section
namespace RosComplex
variable {n m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
def lp {K : Type} [NormedAddCommGroup K] (x : Fin n → K) : ℝ :=
  ‖(WithLp.equiv p (Fin n → K)).symm x‖
def R (z : Fin n → ℂ) := fun i => (z i).re
def J (z : Fin n → ℂ) := fun i => (z i).im

def extension (T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun z i := ⟨T (R z) i, T (J z) i⟩
  map_add' x y := by
    change (fun i => Complex.mk (T (R x + R y) i) (T (J x + J y) i)) = _
    rw [map_add, map_add]
    rfl
  map_smul' c z := by
    change (fun i => Complex.mk (T (c.re • R z - c.im • J z) i)
      (T (c.re • J z + c.im • R z) i)) = _
    rw [map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    rfl

omit [Fact (1 ≤ p)] in
lemma lp_mono {K L : Type} [NormedAddCommGroup K] [NormedAddCommGroup L]
    (hp : 0 < p.toReal) {x : Fin n → K} {y : Fin n → L}
    (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : lp p x ≤ lp p y := by
  unfold lp
  rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
  exact Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _)) (Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (norm_nonneg _) (h i) hp.le) (one_div_nonneg.mpr hp.le)

lemma compare (hp : 0 < p.toReal) (z : Fin n → ℂ) :
    lp p (R z) ≤ lp p z ∧ lp p (J z) ≤ lp p z ∧ lp p z ≤ lp p (R z) + lp p (J z) := by
  refine ⟨lp_mono p hp (fun i => Complex.abs_re_le_norm (z i)),
    lp_mono p hp (fun i => Complex.abs_im_le_norm (z i)), ?_⟩
  let x := fun i => ((z i).re : ℂ)
  let y := fun i => ((z i).im : ℂ) * Complex.I
  have h : z = x + y := funext fun i => (Complex.re_add_im (z i)).symm
  calc
    lp p z = lp p (x + y) := congrArg (lp p) h
    _ ≤ lp p x + lp p y := norm_add_le _ _
    _ ≤ _ := add_le_add (lp_mono p hp (fun i => by simp [x, R]))
      (lp_mono p hp (fun i => by simp [y, J, norm_mul]))

def ros {K : Type} [NormedAddCommGroup K] (w : ℝ) (x : Fin n → K) :=
  max (lp p x) (w * lp 2 x)

lemma compare_ros (hp : 0 < p.toReal) {w : ℝ} (hw : 0 ≤ w) (z : Fin n → ℂ) :
    ros p w (R z) ≤ ros p w z ∧ ros p w (J z) ≤ ros p w z ∧
    ros p w z ≤ ros p w (R z) + ros p w (J z) := by
  obtain ⟨a,b,c⟩ := compare p hp z
  obtain ⟨d,e,f⟩ := compare 2 (by simp) z
  refine ⟨max_le_max a (mul_le_mul_of_nonneg_left d hw),
    max_le_max b (mul_le_mul_of_nonneg_left e hw), max_le ?_ ?_⟩
  · exact c.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have g := mul_le_mul_of_nonneg_left f hw
    rw [mul_add] at g
    exact g.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem transfer (hp : 0 < p.toReal) {w a b : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (h : ∀ x, a * ros p w x ≤ lp p (T x) ∧ lp p (T x) ≤ b * ros p w x)
    (z : Fin n → ℂ) :
    a / 2 * ros p w z ≤ lp p (extension T z) ∧
    lp p (extension T z) ≤ 2 * b * ros p w z := by
  obtain ⟨u,v,s⟩ := compare_ros p hp hw z
  obtain ⟨x,y,t⟩ := compare p hp (extension T z)
  change lp p (T (R z)) ≤ _ at x
  change lp p (T (J z)) ≤ _ at y
  change _ ≤ lp p (T (R z)) + lp p (T (J z)) at t
  constructor
  · have g := mul_le_mul_of_nonneg_left s ha
    rw [mul_add] at g
    linarith [(h (R z)).1, (h (J z)).1]
  · linarith [(h (R z)).2, (h (J z)).2, mul_le_mul_of_nonneg_left u hb,
      mul_le_mul_of_nonneg_left v hb]

#print axioms transfer
end RosComplex
