import Integrated61
noncomputable section
namespace Helson
open MeasureTheory Real Finset
variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ}

theorem cross62 (hp : 1 < p) (cq : Continuous q) (T S : Finset (Fin n)) :
    marg61 p (marg61 p q T) S = marg61 p q (S ∩ T) := by
  funext x
  have c := cq.comp ((mask61_cont (S ∩ T)).comp
    ((continuous_const (y := x)).prodMk (continuous_id (X := Fin n → ℂ))))
  have e (y z : Fin n → ℂ) :
      mask61 T (mask61 S x y) z = mask61 (S ∩ T) x (mask61 T y z) := by
    funext i
    by_cases hi : i ∈ T <;> simp [mask61,hi]
  unfold marg61
  simp_rw [e]
  exact marg61_mass hp c T

theorem stable62 (p : ℝ) (q : (Fin n → ℂ) → ℝ) {T S : Finset (Fin n)} (h : T ⊆ S)
    (x y : Fin n → ℂ) : marg61 p q T (mask61 S x y) = marg61 p q T x := by
  have e (z) : mask61 T (mask61 S x y) z = mask61 T x z := by
    funext i
    by_cases hi : i ∈ T
    · simp [mask61,hi,h hi]
    · simp [mask61,hi]
  unfold marg61
  simp_rw [e]

def entropy62 (p : ℝ) (q : (Fin n → ℂ) → ℝ) :=
  ∫ x, q x * log (q x) ∂bergmanLaw n p

def linear62 (p : ℝ) (q : (Fin n → ℂ) → ℝ) (j : Fin n) :=
  ∫ x, q x * log (diskV p (x j)) ∂bergmanLaw n p

theorem lin_int62 (hp : 1 < p) (cq : Continuous q) (hq : ∀ x, 0 ≤ q x) (j : Fin n) :
    Integrable (fun x => q x * log (diskV p (x j))) (bergmanLaw n p) := by
  obtain ⟨M,hM⟩ := joint_bdd hp cq
  have h := disk_log_integrable hp
  have i := ((bergman_coordinate hp j).integrable_comp h.aestronglyMeasurable).mpr h
  have he : ∀ᵐ x ∂bergmanLaw n p, ‖q x‖ ≤ M := by
    filter_upwards [hM] with x hx
    rwa [norm_of_nonneg (hq x)]
  exact i.bdd_mul' cq.aestronglyMeasurable he

theorem split62 (hp : 1 < p) (cq : Continuous q) (hq : ∀ x, 0 ≤ q x) :
    jointDeficit p q = -(entropy62 p q + ∑ j, linear62 p q j) - n*(p/(p-1)) := by
  have hl := lin_int62 hp cq hq
  have hi : Integrable (fun x => q x * log (q x)) (bergmanLaw n p) :=
    joint_cont_integrable hp (continuous_mul_log.comp cq)
  unfold jointDeficit deficit entropy62 linear62
  rw [← integral_finset_sum _ (fun j _ => hl j),← integral_add hi (integrable_finset_sum _ fun j _ => hl j)]
  congr 2
  apply integral_congr_ae
  filter_upwards [interior_ae n hp] with x hx
  by_cases hz : q x = 0
  · simp [ent,hz]
  have hv (j : Fin n) (_ : j ∈ univ) := diskV_pos p (hx j)
  rw [ent,log_mul hz (prod_pos hv).ne',log_prod _ _ (fun j hj => (hv j hj).ne'),mul_add,mul_sum]

theorem gibbs62 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (eb : b = 0 → a = 0) (ec : c = 0 → a = 0) (ed : d = 0 → a = 0) :
    a - b*(c/d) ≤ a*log a + a*log d - a*log b - a*log c := by
  by_cases h : a = 0
  · simp only [h,zero_mul,add_zero,sub_zero,zero_sub]
    exact neg_nonpos.mpr (by positivity)
  have h1 := mt eb h
  have h2 := mt ec h
  have h3 := mt ed h
  have hz := ha.lt_of_ne (Ne.symm h)
  have ht := log_le_sub_one_of_pos (show 0 < b*(c/d)/a by positivity)
  rw [log_div (by positivity) h,log_mul h1 (by positivity),log_div h2 h3] at ht
  have he := mul_le_mul_of_nonneg_right ht ha
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h] at he
  linarith
end Helson
