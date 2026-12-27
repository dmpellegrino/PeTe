import LPChunks.IterationSupport
import LPChunks.ZeroRankCosts

namespace PTIterationScale
open Finset
noncomputable section
open scoped Classical

theorem uniform_geometric_reduction {X Y J : Type*}
    (size : X → ℕ) (moment : X → Y → ℝ) (cost : X → J → ℝ)
    (K gamma : ℝ) (hk : 0 ≤ K) (hg : 0 < gamma)
    (B : ℝ) (hB : 1 ≤ B) (hconst : K ≤ (1-(27/32 : ℝ)^gamma)/2*B^gamma) :
    ∀ (D eta : ℝ) (T : ℕ), 0 < D → 0 < eta → eta ≤ 1 →
      B*D/eta^(1/gamma) ≤ T →
      (∀ x y, 0 ≤ moment x y) →
      (∀ x, T < size x →
        ∃ z e, (size z : ℝ) ≤ (27/32 : ℝ)*size x ∧ 0 ≤ e ∧
          e ≤ K*((size x : ℝ)/D)^(-gamma) ∧
          (∀ y, (1-e)*moment x y ≤ moment z y ∧
            moment z y ≤ (1+e)*moment x y) ∧
          (∀ j, cost z j = cost x j)) →
      ∀ x, ∃ z, size z ≤ T ∧
        (∀ y, (1-eta)*moment x y ≤ moment z y ∧
          moment z y ≤ (1+eta)*moment x y) ∧
        (∀ j, cost z j = cost x j) := by
  intro D eta T hd he he1 hcut hm hred x
  let b := fun z : X => concreteIterationBudget T eta gamma (size z)
  have ht : 0 ≤ (T : ℝ) := by positivity
  have bounds (z : X) : 0 ≤ b z ∧ b z ≤ eta/2 :=
    iteration_budget_bounds _ _ _ _ ht he.le hg
  refine iteration_relative_induction size T moment cost b eta he.le he1
    (fun z => (bounds z).1) hm ?_ x (bounds x).2
  intro u hu
  obtain ⟨z,e,hs,h0,herr,hrel,hcost⟩ := hred u hu
  have hn : (T : ℝ) < size u := by exact_mod_cast hu
  have hp := ht.trans_lt hn
  have hl : (size z : ℝ) < size u := by linarith
  have hs' : size z < size u := by exact_mod_cast hl
  have hpay : e + b z ≤ b u :=
    iteration_budget_step _ _ _ _ _ _ ht he.le hg hn hs
      (herr.trans (iteration_cutoff_error _ _ _ _ _ _ _ hk hB hd hp ht he hg hconst hcut))
  exact ⟨z,e,hs',h0,by linarith [(bounds z).1,(bounds u).2],hpay,hrel,hcost⟩


def uniformSupport {I : Type*} [Fintype I] (w : I → ℝ) := univ.filter (fun i => w i ≠ 0)

theorem uniform_weighted_iteration {I Y J : Type*} [Fintype I]
    (f : Y → I → ℝ) (c : J → I → ℝ) (hf : ∀ y i, 0 ≤ f y i)
    (K g : ℝ) (hk : 0 ≤ K) (hg : 0 < g)
    (B : ℝ) (hB : 1 ≤ B) (hconst : K ≤ (1-(27/32 : ℝ)^g)/2*B^g) :
    ∀ (D eta : ℝ) (T : ℕ), 0 < D → 0 < eta → eta ≤ 1 →
      B*D/eta^(1/g) ≤ T →
      (∀ (w : I → ℝ), (∀ i, 0 ≤ w i) → ∀ S : Finset I, T < S.card →
        ∃ q : S → ℝ, (∀ i, 0 ≤ q i) ∧
          32*(uniformSupport q).card ≤ 27*S.card ∧
          (∀ j, (∑ i : S, q i*(w i*c j i)) = ∑ i : S, w i*c j i) ∧
          ∀ y, |∑ i : S, (q i-1)*(w i*f y i)| ≤
            K*((S.card : ℝ)/D)^(-g)*(∑ i : S, w i*f y i)) →
      ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ (uniformSupport u).card ≤ T ∧
        (∀ y, (1-eta)*(∑ i, f y i) ≤ (∑ i, u i*f y i) ∧
          (∑ i, u i*f y i) ≤ (1+eta)*(∑ i, f y i)) ∧
        (∀ j, (∑ i, u i*c j i) = ∑ i, c j i) := by
  let X := {w : I → ℝ // ∀ i, 0 ≤ w i}
  let size := fun w : X => (uniformSupport w.val).card
  let M := fun (w : X) (y : Y) => ∑ i, w.val i*f y i
  let C := fun (w : X) (j : J) => ∑ i, w.val i*c j i
  have H := uniform_geometric_reduction size M C K g hk hg B hB hconst
  intro D eta T hd he he1 hcut h
  have hm (w : X) (y : Y) : 0 ≤ M w y :=
    sum_nonneg fun i _ => mul_nonneg (w.property i) (hf y i)
  let start : X := ⟨fun _ => 1,fun _ => zero_le_one⟩
  apply (H D eta T hd he he1 hcut hm ?_ start).elim
  · rintro z ⟨hz,hy,hc⟩
    exact ⟨z.val,z.property,hz,by simpa [M,start] using hy,by simpa [C,start] using hc⟩
  intro w hw
  let S := uniformSupport w.val
  obtain ⟨q,hq,hs,hc,hy⟩ := h w.val w.property S hw
  have hout (i : I) (hi : i ∉ S) : w.val i = 0 := by simpa [S,uniformSupport] using hi
  obtain ⟨u,hu,hn,hu',hw'⟩ := iteration_update_support S w.val q w.property hq hout
  let e := K*((S.card : ℝ)/D)^(-g)
  refine ⟨⟨u,hu⟩,e,?_,by unfold e; positivity,le_rfl,?_,?_⟩
  · have hn' : 32*(uniformSupport u).card ≤ 27*S.card := (Nat.mul_le_mul_left 32 hn).trans hs
    have hreal : (32 : ℝ)*(uniformSupport u).card ≤ 27*S.card := by exact_mod_cast hn'
    change ((uniformSupport u).card : ℝ) ≤ 27/32*(S.card : ℝ)
    linarith
  · intro y
    change (1-e)* (∑ i, w.val i*f y i) ≤ (∑ i, u i*f y i) ∧
      (∑ i, u i*f y i) ≤ (1+e)*(∑ i, w.val i*f y i)
    rw [hu' (f y),hw' (f y)]
    have ha := hy y
    simp only [sub_mul, one_mul, sum_sub_distrib] at ha
    obtain ⟨hl,hr⟩ := abs_le.mp ha
    unfold e
    constructor <;> linarith
  · intro j
    exact (hu' (c j)).trans ((hc j).trans (hw' (c j)).symm)


theorem uniform_positive_iteration {I Y J : Type*} [Fintype I] [Fintype J]
    (f : Y → I → ℝ) (c : J → I → ℝ) (hf : ∀ y i, 0 ≤ f y i)
    (K g : ℝ) (hk : 0 ≤ K) (hg : 0 < g)
    (B : ℝ) (hB : 1 ≤ B) (hconst : K ≤ (1-(27/32 : ℝ)^g)/2*B^g) :
    ∀ (D eta : ℝ) (T : ℕ), 0 < D → 0 < eta → eta ≤ 1 →
      B*D/eta^(1/g) ≤ T → 128*Fintype.card J ≤ T →
      (∀ (w : I → ℝ), (∀ i, 0 ≤ w i) → ∀ S : Finset I, T < S.card →
        (∃ y, ∃ i : S, w i*f y i ≠ 0) →
        ∃ q : S → ℝ, (∀ i, 0 ≤ q i) ∧
          32*(uniformSupport q).card ≤ 27*S.card ∧
          (∀ j, (∑ i : S, q i*(w i*c j i)) = ∑ i : S, w i*c j i) ∧
          ∀ y, |∑ i : S, (q i-1)*(w i*f y i)| ≤
            K*((S.card : ℝ)/D)^(-g)*(∑ i : S, w i*f y i)) →
      ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ (uniformSupport u).card ≤ T ∧
        (∀ y, (1-eta)*(∑ i, f y i) ≤ (∑ i, u i*f y i) ∧
          (∑ i, u i*f y i) ≤ (1+eta)*(∑ i, f y i)) ∧
        (∀ j, (∑ i, u i*c j i) = ∑ i, c j i) := by
  have H := uniform_weighted_iteration f c hf K g hk hg B hB hconst
  intro D eta T hd he he1 hcut hj h
  apply H D eta T hd he he1 hcut
  intro w hw S hs
  by_cases hn : ∃ y, ∃ i : S, w i*f y i ≠ 0
  · exact h w hw S hs hn
  push_neg at hn
  let v : S → J → ℝ := fun i j => w i*c j i
  obtain ⟨q,hq,hsize,hcost⟩ := PTCost.zero_rank_costs v
  rw [Module.finrank_fintype_fun_eq_card] at hsize
  refine ⟨q,hq,?_,?_,?_⟩
  · change (uniformSupport q).card ≤ Fintype.card J at hsize
    omega
  · intro j
    have hc := congrFun hcost j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] using hc
  · intro y
    simp [hn y]

#print axioms uniform_positive_iteration
end
end PTIterationScale
