/- The weight and multiplier lemma. -/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
import Qudit_V10_WeightsMinimizer
import Qudit_V10_WeightedFinal
import Qudit_V10_WeightsChoice

namespace QuditWeights
open scoped BigOperators Topology
open Classical Set Filter
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I]

def l (S : I→Finset V) (lam : V→ℝ) (i : I) : ℝ := ∑ v∈S i, lam v

def active (a : I→ℝ) : Finset I := Finset.univ.filter (fun i => 0<a i)

def f (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ) : ℝ :=
  (∑ v, lam v) + ∑ i ∈ active a, a i^2 / l S lam i

def Feasible (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ) : Prop :=
  (∀ v,0≤lam v) ∧ ∀ i, 0<a i → 0<l S lam i

def IsMinimizer (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ) : Prop :=
  Feasible S a lam ∧ ∀ mu, Feasible S a mu → f S a lam ≤ f S a mu

def b (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ) (i : I) : ℝ :=
  if 0<a i then a i / l S lam i else 0

def load (S : I→Finset V) (x : I→ℝ) (v : V) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => v ∈ S i), x i ^ 2

def Admissible (S : I→Finset V) (x : I→ℝ) : Prop :=
  (∀ i,0≤x i) ∧ ∀ v, load S x v ≤ 1

def objective (a x : I→ℝ) : ℝ := ∑ i, a i*x i

def pickLoad (a : I→ℝ) (rho : I→V) (v : V) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => rho i = v), a i^2

def perturb (lam : V→ℝ) (v : V) (t : ℝ) : V→ℝ :=
  fun u => lam u + if u=v then t else 0

@[simp] theorem perturb_zero (lam : V→ℝ) (v : V) : perturb lam v 0 = lam := by
  funext u
  simp [perturb]

theorem sum_perturb (lam : V→ℝ) (v : V) (t : ℝ) :
    ∑ u, perturb lam v t u = (∑ u, lam u) + t := by
  simp [perturb,Finset.sum_add_distrib]

theorem load_perturb (S : I→Finset V) (lam : V→ℝ) (v : V) (t : ℝ) (i : I) :
    l S (perturb lam v t) i = l S lam i + if v∈S i then t else 0 := by
  unfold l perturb
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']

theorem feasible_perturb_nonneg (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (h : Feasible S a lam) (v : V) (t : ℝ) (ht : 0≤t) :
    Feasible S a (perturb lam v t) := by
  refine ⟨fun u => ?_, fun i hi => ?_⟩
  · unfold perturb
    split <;> linarith [h.1 u]
  · rw [load_perturb]
    split <;> linarith [h.2 i hi]

theorem load_ge_coord (S : I→Finset V) (lam : V→ℝ)
    (h : ∀ v,0≤lam v) (i : I) (v : V) (hv : v∈S i) :
    lam v ≤ l S lam i := Finset.single_le_sum (fun u _ => h u) hv

theorem feasible_perturb_open (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (h : Feasible S a lam) (v : V) (t : ℝ) (ht : -lam v<t) :
    Feasible S a (perturb lam v t) := by
  refine ⟨fun u => ?_,fun i hi => ?_⟩
  · unfold perturb
    by_cases hu : u=v
    · subst u
      simp
      linarith
    · simp [hu,h.1 u]
  · rw [load_perturb]
    by_cases hv : v∈S i
    · rw [if_pos hv]
      linarith [load_ge_coord S lam h.1 i v hv]
    · rw [if_neg hv,add_zero]
      exact h.2 i hi

theorem b_nonneg (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ) (h : Feasible S a lam) (i : I) :
    0≤b S a lam i := by
  unfold b
  split
  · exact div_nonneg (le_of_lt ‹0<a i›) (le_of_lt (h.2 i ‹0<a i›))
  · exact le_rfl

theorem b_zero (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ) (i : I) (ha : a i = 0) :
    b S a lam i = 0 := by simp [b,ha]

theorem multiplier_identity (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (ha : ∀ i,0≤a i) (h : Feasible S a lam) (i : I) :
    a i = b S a lam i * l S lam i := by
  unfold b
  by_cases hi : 0<a i
  · rw [if_pos hi,div_mul_cancel₀ _ (ne_of_gt (h.2 i hi))]
  · have h0 : a i=0 := le_antisymm (le_of_not_gt hi) (ha i)
    rw [if_neg hi,zero_mul,h0]

theorem derivative_sum (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (v : V) :
    ∑ i∈active a, (if v∈S i then -(a i^2/l S lam i^2) else 0) =
      -load S (b S a lam) v := by
  unfold active load b
  rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hp : 0<a i <;> by_cases hv : v∈S i <;>
    simp [hp,hv,div_pow]

theorem term_deriv (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (h : Feasible S a lam) (v : V) (i : I) (hi : 0<a i) :
    HasDerivAt (fun t:ℝ => a i^2 / l S (perturb lam v t) i)
      (if v∈S i then -(a i^2/l S lam i^2) else 0) 0 := by
  simp_rw [load_perturb]
  by_cases hv : v∈S i
  · simp only [if_pos hv]
    have hd : HasDerivAt (fun t:ℝ => l S lam i+t) 1 0 :=
      (hasDerivAt_id 0).const_add _
    have hc : HasDerivAt (fun _:ℝ => a i^2) 0 0 := hasDerivAt_const _ _
    have hdiv := hc.div hd (by simpa using ne_of_gt (h.2 i hi))
    simpa [neg_div] using hdiv
  · simp only [if_neg hv,add_zero]
    exact hasDerivAt_const _ _

theorem cost_deriv (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (h : Feasible S a lam) (v : V) :
    HasDerivAt (fun t:ℝ => f S a (perturb lam v t)) (1-load S (b S a lam) v) 0 := by
  unfold f
  simp_rw [sum_perturb]
  have h1 : HasDerivAt (fun t:ℝ => (∑ u,lam u)+t) 1 0 :=
    (hasDerivAt_id 0).const_add _
  have h2 := HasDerivAt.sum (u:=active a) (fun i hi => term_deriv S a lam h v i (Finset.mem_filter.mp hi).2)
  have hd := h1.add h2
  rw [derivative_sum] at hd
  simpa only [sub_eq_add_neg] using hd


theorem cost_derivative_nonneg (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (h : IsMinimizer S a lam) (v : V) :
    0≤1-load S (b S a lam) v := by
  let g := fun t:ℝ => f S a (perturb lam v t)
  have hd : HasDerivAt g (1-load S (b S a lam) v) 0 := cost_deriv S a lam h.1 v
  have hmin : IsMinOn g (Ici 0) 0 := by
    intro t ht
    simpa [g] using h.2 (perturb lam v t) (feasible_perturb_nonneg S a lam h.1 v t ht)
  have hy : (1:ℝ)∈posTangentConeAt (Ici 0) 0 := by
    rw [one_mem_posTangentConeAt_iff_mem_closure,Set.inter_eq_left.mpr Ioi_subset_Ici_self,closure_Ioi]
    exact Set.mem_Ici.mpr (le_refl (0:ℝ))
  have hnon := hmin.localize.hasFDerivWithinAt_nonneg hd.hasDerivWithinAt.hasFDerivWithinAt hy
  simpa using hnon

theorem cost_derivative_zero (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (h : IsMinimizer S a lam) (v : V) (hv : 0<lam v) :
    1-load S (b S a lam) v = 0 := by
  let g := fun t:ℝ => f S a (perturb lam v t)
  have hd : HasDerivAt g (1-load S (b S a lam) v) 0 := cost_deriv S a lam h.1 v
  have hmin : IsMinOn g (Ioi (-lam v)) 0 := by
    intro t ht
    simpa [g] using h.2 (perturb lam v t) (feasible_perturb_open S a lam h.1 v t ht)
  have hnh : Ioi (-lam v) ∈ 𝓝 (0:ℝ) := Ioi_mem_nhds (neg_lt_zero.mpr hv)
  exact (hmin.localize.isLocalMin hnh).hasDerivAt_eq_zero hd

theorem admissible_of_minimizer (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (h : IsMinimizer S a lam) : Admissible S (b S a lam) :=
  ⟨b_nonneg S a lam h.1, fun v => sub_nonneg.mp (cost_derivative_nonneg S a lam h v)⟩

theorem complementarity (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (h : IsMinimizer S a lam) (v : V) (hv : 0<lam v) :
    load S (b S a lam) v = 1 := by
  linarith [cost_derivative_zero S a lam h v hv]


theorem load_eq_siteEnergy (S : I→Finset V) (x : I→ℝ) (v : V) :
    load S x v = QuditWeightedFinal.siteEnergy S x v := by
  unfold load QuditWeightedFinal.siteEnergy
  rw [Finset.sum_filter]

theorem admissible_iff (S : I→Finset V) (x : I→ℝ) :
    Admissible S x ↔ QuditWeightedFinal.admissible S x := by
  unfold Admissible QuditWeightedFinal.admissible
  simp only [load_eq_siteEnergy]

theorem optimum (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ) (ha : ∀ i,0≤a i)
    (h : IsMinimizer S a lam) :
    (∀ x,Admissible S x → objective a x ≤ ∑ v,lam v) ∧
      objective a (b S a lam) = ∑ v,lam v := by
  have hb := (admissible_iff S (b S a lam)).mp (admissible_of_minimizer S a lam h)
  have hrel (i : I) : a i = QuditWeightedFinal.supportSum S lam i * b S a lam i := by
    rw [mul_comm]
    exact multiplier_identity S a lam ha h.1 i
  have hsat (v : V) (hv : 0<lam v) : QuditWeightedFinal.siteEnergy S (b S a lam) v = 1 := by
    rw [←load_eq_siteEnergy]
    exact complementarity S a lam h v hv
  simpa only [← admissible_iff,objective] using
    QuditWeightedFinal.dual_optimum S a (b S a lam) lam hb h.1.1 hrel hsat

def W (S : I→Finset V) (a : I→ℝ) : ℝ :=
  sSup (objective a '' {x : I→ℝ | Admissible S x})

theorem max_attained (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (ha : ∀ i,0≤a i) (h : IsMinimizer S a lam) :
    IsGreatest (objective a '' {x : I→ℝ | Admissible S x}) (∑ v,lam v) := by
  have ho := optimum S a lam ha h
  refine ⟨⟨b S a lam,admissible_of_minimizer S a lam h,ho.2⟩,?_⟩
  rintro z ⟨x,hx,rfl⟩
  exact ho.1 x hx

theorem W_eq_multiplier (S : I→Finset V) (a : I→ℝ) (lam : V→ℝ)
    (ha : ∀ i,0≤a i) (h : IsMinimizer S a lam) :
    W S a = ∑ v,lam v :=
  (max_attained S a lam ha h).csSup_eq

theorem exists_minimizer (S : I→Finset V) (a : I→ℝ)
    (ha : ∀ i,0≤a i) (hS : ∀ i,(S i).Nonempty) :
    ∃ lam, IsMinimizer S a lam := by
  obtain ⟨lam,hd,hm⟩ := QuditWeightsMinimizer.exists_minimizer S a ha hS
  refine ⟨lam,hd,?_⟩
  intro mu hmu
  have hmin := hm mu hmu
  rw [QuditWeightsMinimizer.cost_filter S a ha lam,
    QuditWeightsMinimizer.cost_filter S a ha mu] at hmin
  exact hmin


/-- Lemma 2.2: existence, attainment, complementary slackness, and the
    distinguished-site estimate, with the original constant r. -/
theorem lemma22 (S : I→Finset V) (a : I→ℝ) (r : ℕ)
    (hr : 0<r) (hcard : ∀ i,(S i).card=r) (ha : ∀ i,0≤a i) :
    ∃ (lam : V→ℝ) (x : I→ℝ) (rho : I→V),
      (∀ v,0≤lam v) ∧ Admissible S x ∧
      (∀ i,a i=x i*l S lam i) ∧
      (∀ v,0<lam v → load S x v = 1) ∧
      W S a = (∑ v,lam v) ∧ objective a x = W S a ∧
      (∀ i,a i=0 → x i=0) ∧
      (∀ i,rho i∈S i) ∧
      (∑ v,Real.sqrt (pickLoad a rho v)) ≤ r * W S a := by
  have hE (i : I) : (S i).Nonempty := Finset.card_pos.mp (by rw [hcard i]; exact hr)
  obtain ⟨lam,h⟩ := exists_minimizer S a ha hE
  have hb := admissible_of_minimizer S a lam h
  have hrel := multiplier_identity S a lam ha h.1
  have hw := W_eq_multiplier S a lam ha h
  have hd := optimum S a lam ha h
  obtain ⟨rho,hrho,hrest⟩ := QuditWeightsChoice.exists_choice S a (b S a lam) lam r
    hE (fun i => le_of_eq (hcard i)) h.1.1 ((admissible_iff S _).mp hb)
    (fun i => by rw [mul_comm]; exact hrel i)
  refine ⟨lam,b S a lam,rho,h.1.1,hb,hrel,?_ ,hw,hd.2.trans hw.symm,
    b_zero S a lam,hrho,?_⟩
  · exact complementarity S a lam h
  · rw [hw]
    simpa only [pickLoad,Finset.sum_filter] using hrest

end
end QuditWeights

#print axioms QuditWeights.cost_deriv
#print axioms QuditWeights.cost_derivative_nonneg
#print axioms QuditWeights.complementarity
#print axioms QuditWeights.W_eq_multiplier
#print axioms QuditWeights.lemma22
