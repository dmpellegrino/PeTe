import ReflectD
import BaseMaxD
import InsertD
namespace TypicalBH
open MeasureTheory Real Radial Finset
theorem maximalD {m n : ℕ} (S : Finset (Fin n)) (w : IdxD m n → ℝ)
    (hw : ∀ α, |w α| = 1) {t : ℝ} (ht : 0 < t) :
    (gaussian (VecD m n)).real (overD S w t) ≤
      4^S.card * (((full m n).card:ℝ)/2/t^2) := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
    simp only [card_empty,pow_zero,one_mul]
    have h := baseMaxD w hw ht
    rw [Fintype.card_coe] at h
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
    rintro a ⟨x,hx⟩
    simpa using hx
  | @insert i S hi ih =>
    let z := fun α : IdxD m n => w α * (-1:ℝ)^α.val i
    have hz : ∀ α, |z α| = 1 := by intro α; simp [z,abs_mul,abs_pow,hw]
    refine (measureReal_mono (insertD S w t i hi)).trans ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add (reflectBoundD S w t i) (reflectBoundD S z t i)).trans ?_
    rw [card_insert_of_notMem hi,pow_succ]
    linarith only [ih w hw, ih z hz]

theorem cubeTailD {m n : ℕ} [NeZero n] {u : ℝ} (hu : 0 < u) :
    (gaussian (VecD m n)).real {a | u*√((full m n).card:ℝ) < realSupD (√2 • a)} ≤
      (4:ℝ)^n/u^2 := by
  have hn : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  let t := u*√((full m n).card:ℝ)/√2
  have ht : 0 < t := by unfold t; positivity
  have h := maximalD (m := m) (n := n) univ (fun _ => 1) (by simp) ht
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h.trans_eq ?_)
  · intro a ha
    by_contra hbad
    change u*√((full m n).card:ℝ) < realSupD (√2 • a) at ha
    apply not_le.mpr ha
    unfold realSupD
    let _ : Nonempty (CubeD n) := ⟨fun _ => ⟨1,by norm_num⟩⟩
    apply ciSup_le
    intro x
    have hx : |realPolyD a x| ≤ t := by
      by_contra! hh
      exact hbad ⟨x,by simpa [realPolyD] using hh⟩
    have eq : realPolyD (√2 • a) x = √2 * realPolyD a x := by
      simp [realPolyD,PiLp.smul_apply,Finset.mul_sum,mul_assoc]
    rw [eq,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < √2)).mp hx
  · unfold t
    rw [card_univ,Fintype.card_fin,div_pow,mul_pow,sq_sqrt hn.le,sq_sqrt (by norm_num)]
    field_simp
#print axioms maximalD
#print axioms cubeTailD
end TypicalBH
