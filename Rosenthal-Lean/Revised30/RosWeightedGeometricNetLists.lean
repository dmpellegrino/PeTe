import RosWeightedGeometricNetMixed

open Finset
namespace RosWeighted
noncomputable section
variable {J : ℕ} {l : Fin J → ℕ} {K : Type} [NormedField K]

def listGauge (p : ℝ) (g : (j : Fin J) → Fin (l j) → K) : ℝ :=
  max ((listMoment p g)^(1/p)) ((listMoment 2 g)^(1/2:ℝ))

abbrev listIndex (l : Fin J → ℕ) := Sigma (fun j : Fin J => Fin (l j))

def listFlatten (l : Fin J → ℕ) : ((j : Fin J) → Fin (l j) → K) ≃ (listIndex l → K) :=
  ⟨fun g d => g d.1 d.2, fun g j k => g ⟨j,k⟩, fun _ => rfl, fun f => by
    funext d; cases d; rfl⟩

def listWeight (l : Fin J → ℕ) (d : listIndex l) : ℝ := ((l d.1:ℕ):ℝ)⁻¹

theorem listMoment_eq_weighted (p : ℝ) (g : (j : Fin J) → Fin (l j) → K) :
    listMoment p g = ∑ d : listIndex l, listWeight l d * ‖listFlatten l g d‖^p := by
  unfold listMoment
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro j hj
  simp only [listWeight, listFlatten, Equiv.coe_fn_mk, ← mul_sum,div_eq_mul_inv]
  ring

theorem listGauge_eq_mixed (p : ℝ) (g : (j : Fin J) → Fin (l j) → K) :
    listGauge p g = mixedGauge p (listWeight l) (listFlatten l g) := by
  unfold listGauge mixedGauge weightedMomentRoot
  rw [listMoment_eq_weighted p g,listMoment_eq_weighted 2 g]

theorem listGauge_net [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (p : ℝ) (hp : 1 ≤ p) (hl : ∀ j, 0 < l j) (rho : ℝ) (hrho : 0 < rho) :
    ∃ N : Finset ((j : Fin J) → Fin (l j) → K),
      (∀ y ∈ N, listGauge p y ≤ 1) ∧
      (∀ x, listGauge p x ≤ 1 → ∃ y ∈ N, listGauge p (x-y) ≤ rho) ∧
      (N.card : ℝ) ≤ (1+2/rho)^((∑ j,l j)*Module.finrank ℝ K) := by
  classical
  let w := listWeight l
  let e := listFlatten (K := K) l
  have hw : ∀ d, 0 < w d := by
    intro d
    exact inv_pos.mpr (by exact_mod_cast hl d.1)
  obtain ⟨N,hN,hcov,hcard⟩ := mixedGauge_net (E := K) p hp w hw rho hrho
  refine ⟨N.map e.symm.toEmbedding,?_,?_,?_⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
    rw [listGauge_eq_mixed]
    change mixedGauge p w (e (e.symm u)) ≤ 1
    rw [e.apply_symm_apply]
    exact hN u hu
  · intro x hx
    obtain ⟨u,hu,hub⟩ := hcov (e x) (by
      rw [listGauge_eq_mixed] at hx
      exact hx)
    refine ⟨e.symm u,mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
    rw [listGauge_eq_mixed]
    change mixedGauge p w (e (x-e.symm u)) ≤ rho
    have he : e (x-e.symm u) = e x-u := by
      funext d
      cases d with
      | mk j a => rfl
    rw [he]
    exact hub
  · rw [card_map]
    simpa [listIndex,Fintype.card_sigma] using hcard

theorem real_listGauge_net (p : ℝ) (hp : 1 ≤ p) (hl : ∀ j, 0 < l j) (rho : ℝ) (hrho : 0 < rho) :
    ∃ N : Finset ((j : Fin J) → Fin (l j) → ℝ),
      (∀ y ∈ N, listGauge p y ≤ 1) ∧
      (∀ x, listGauge p x ≤ 1 → ∃ y ∈ N, listGauge p (x-y) ≤ rho) ∧
      (N.card : ℝ) ≤ (1+2/rho)^(∑ j,l j) := by
  simpa using listGauge_net (K := ℝ) p hp hl rho hrho

theorem complex_listGauge_net (p : ℝ) (hp : 1 ≤ p) (hl : ∀ j, 0 < l j) (rho : ℝ) (hrho : 0 < rho) :
    ∃ N : Finset ((j : Fin J) → Fin (l j) → ℂ),
      (∀ y ∈ N, listGauge p y ≤ 1) ∧
      (∀ x, listGauge p x ≤ 1 → ∃ y ∈ N, listGauge p (x-y) ≤ rho) ∧
      (N.card : ℝ) ≤ (1+2/rho)^((∑ j,l j)*2) := by
  letI : FiniteDimensional ℝ ℂ := FiniteDimensional.of_fintype_basis Complex.basisOneI
  have hd : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  simpa [hd] using listGauge_net (K := ℂ) p hp hl rho hrho

#print axioms real_listGauge_net
#print axioms complex_listGauge_net
end
end RosWeighted
