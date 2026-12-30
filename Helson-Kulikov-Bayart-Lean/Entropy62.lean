import Cross62
import Transfer62
noncomputable section
namespace Helson
open MeasureTheory Real Finset
variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ}

theorem ratio62 (hp : 1 < p) (cq : Continuous q) (hq : ∀ x, 0 ≤ q x)
    (S T : Finset (Fin n)) :
    let B := marg61 p q S
    let C := marg61 p q T
    let D := marg61 p q (S ∩ T)
    Integrable (fun x => B x * (C x / D x)) (bergmanLaw n p) ∧
    (∫ x, B x * (C x / D x) ∂bergmanLaw n p) ≤ ∫ x, q x ∂bergmanLaw n p := by
  intro B C D
  have c := marg61_cont hp cq
  have h := marg61_nonneg p hq
  have e : marg61 p B T = D := by unfold B D; rw [cross62 hp cq,inter_comm]
  have m : Measurable (fun x => C x / D x) := (c T).measurable.div (c _).measurable
  have hi := joint_cont_integrable hp (c T)
  have hd (x) : D x * (C x / D x) ≤ C x := by
    by_cases z : D x = 0
    · rw [z,zero_mul]; exact h T x
    rw [mul_div_cancel₀ _ z]
  have hi' : Integrable (fun x => D x * (C x/D x)) (bergmanLaw n p) := by
    apply hi.mono' ((c _).measurable.mul m).aestronglyMeasurable
    filter_upwards with x
    rw [norm_of_nonneg (mul_nonneg (h _ _) (div_nonneg (h _ _) (h _ _)))]
    exact hd x
  have ht := transport62 hp (c S) (h S) T m (by
    intro x y
    unfold C D
    rw [stable62 p q (Subset.refl T),stable62 p q inter_subset_right]) (by
      change Integrable (fun x => marg61 p B T x * (C x/D x)) _
      rw [e]; exact hi')
  refine ⟨ht.1,ht.2.trans_le ?_⟩
  change (∫ x, marg61 p B T x * (C x/D x) ∂bergmanLaw n p) ≤ _
  rw [e]
  exact (integral_mono hi' hi hd).trans_eq (marg61_mass hp cq T)

theorem info62 (hp : 1 < p) (cq : Continuous q) (hq : ∀ x, 0 ≤ q x)
    (S T : Finset (Fin n)) :
    entropy62 p (marg61 p q S) + entropy62 p (marg61 p q T) ≤
      entropy62 p (marg61 p q (S ∪ T)) + entropy62 p (marg61 p q (S ∩ T)) := by
  let A := marg61 p q (S ∪ T)
  let B := marg61 p q S
  let C := marg61 p q T
  let D := marg61 p q (S ∩ T)
  have ca := marg61_cont hp cq (S ∪ T)
  have ha := marg61_nonneg p hq (S ∪ T)
  have e (U : Finset (Fin n)) (h : U ⊆ S ∪ T) :
      Integrable (fun x => A x * log (marg61 p q U x)) (bergmanLaw n p) ∧
      (∫ x, A x * log (marg61 p q U x) ∂bergmanLaw n p) = entropy62 p (marg61 p q U) ∧
      ∀ᵐ x ∂bergmanLaw n p, marg61 p q U x = 0 → A x = 0 := by
    have t := marg_transport62 hp ca ha U measurable_log
      (joint_cont_integrable hp (continuous_mul_log.comp (marg61_cont hp ca U)))
    have z := ac62 hp ca ha U
    rw [marg61_tower hp cq h] at t z
    exact ⟨t.1,t.2,z⟩
  obtain ⟨ib,eb,zb⟩ := e S subset_union_left
  obtain ⟨ic,ec,zc⟩ := e T subset_union_right
  obtain ⟨id',ed,zd⟩ := e (S ∩ T) (inter_subset_left.trans subset_union_left)
  obtain ⟨ir,hr⟩ := ratio62 hp cq hq S T
  have ia : Integrable (fun x => A x * log (A x)) (bergmanLaw n p) :=
    joint_cont_integrable hp (continuous_mul_log.comp ca)
  have im := joint_cont_integrable hp ca
  have ht := integral_mono_ae (im.sub ir) (((ia.add id').sub ib).sub ic) (by
    filter_upwards [zb,zc,zd] with x b c d
    exact gibbs62 (ha x) (marg61_nonneg p hq S x) (marg61_nonneg p hq T x)
      (marg61_nonneg p hq _ x) b c d)
  rw [integral_sub' im ir,integral_sub' ((ia.add id').sub ib) ic,integral_sub' (ia.add id') ib,integral_add' ia id',
    eb,ec,ed,marg61_mass hp cq] at ht
  change _ ≤ entropy62 p A + _
  unfold entropy62 at *
  linarith only [ht,hr]

#print axioms info62
end Helson
