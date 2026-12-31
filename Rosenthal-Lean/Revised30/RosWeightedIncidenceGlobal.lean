import RosWeightedIncidenceFailure
import RosWeightedRiskSum
open Finset
namespace RosWeighted
noncomputable section

variable {M J : ℕ} {l : Fin J → ℕ}

def allIncidenceFailure (q : (j : Fin J) → Fin M → Fin (l j))
    (p d C : ℝ) (k0 : ℕ) : Finset (Fin J → Equiv.Perm (Fin M)) :=
  (range (J+1)).biUnion fun i => (range M).biUnion fun j =>
    incidenceFailure q p d C (k0+i) (j+1)

theorem allIncidenceFailure_mass (q : (j : Fin J) → Fin M → Fin (l j))
    (hM : 0 < M) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
    (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
    (hL : ∑ j, l j ≤ M)
    (p d C : ℝ) (hp : 2 < p) (hd0 : 0 < d) (hd1 : d < 1)
    (k0 : ℕ) (hk0 : 1 ≤ k0)
    (hr : 16*(2+p/d) ≤ (2:ℝ)*k0)
    (hC : 16*(2+(p-1)/d) ≤ C)
    (hlog : 4 ≤ d*Real.log (2*(k0:ℝ)))
    (hlog2 : Real.log 2 ≤ (d/8)*Real.log (k0:ℝ)) :
    RosUnion.mass (allIncidenceFailure q p d C k0) ≤ 4*(1/2:ℝ)^k0 := by
  classical
  unfold allIncidenceFailure
  refine (mass_biUnion_le_sum _ _).trans ?_
  refine (sum_le_sum (fun i hi => mass_biUnion_le_sum _ _)).trans ?_
  refine (sum_le_sum (fun i hi => sum_le_sum (fun j hj => ?_))).trans
    (incidence_risk_sum k0 (J+1) M hk0 (d/8) (by positivity) hlog2)
  have hk : 0 < k0+i := by omega
  have hk' : (0:ℝ) < k0+i := by positivity
  have hri : 16*(2+p/d) ≤ (2:ℝ)*(k0+i) := by push_cast; linarith
  have hli : 4 ≤ d*Real.log (2*((k0+i:ℕ):ℝ)) := by
    apply hlog.trans
    apply mul_le_mul_of_nonneg_left _ hd0.le
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have h := incidenceFailure_mass q hM hl hd hq hL p d C hp hd0 hd1 (k0+i) (j+1)
    hk (by omega) (by push_cast; exact hri) hC hli
  refine h.trans (Real.exp_le_exp.mpr ?_)
  let t : ℝ := ((k0+i:ℕ):ℝ)
  have ht : 1 ≤ t := by dsimp [t]; exact_mod_cast (by omega : 1 ≤ k0+i)
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlogt : Real.log t ≤ Real.log (2*t) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmul : t*Real.log t ≤ (2*t)*Real.log (2*t) :=
    mul_le_mul (by linarith) hlogt hlt (by linarith)
  have hcoef : 0 ≤ d/8*(j+1:ℕ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hmul hcoef
  dsimp [t] at hm
  nlinarith only [hm]

/-- Outside the bad event, the manuscript's simultaneous incidence
inequality holds at every even threshold r=2k >= 2*k0. -/
theorem incidence_good_of_not_failure (q : (j : Fin J) → Fin M → Fin (l j))
    [Nonempty (Fin M)] (p d C : ℝ) (hC : 0 ≤ C) (k0 : ℕ)
    (π : Fin J → Equiv.Perm (Fin M)) (hπ : π ∉ allIncidenceFailure q p d C k0) :
    ∀ k ≥ k0, ∀ A : (j : Fin J) → Finset (Fin (l j)),
      targetDensity A ≤ (2*(k:ℝ))^(1-d) →
      ((univ.filter fun s : Fin M => 2*k ≤
        (hitLists (fun j => liftedTarget (q j) (A j)) π s).card).card : ℝ) ≤
        C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
          (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ))) := by
  classical
  intro k hk A hA
  let H := univ.filter fun s : Fin M => 2*k ≤
    (hitLists (fun j => liftedTarget (q j) (A j)) π s).card
  let h := H.card
  change (h:ℝ) ≤ _
  by_contra! hbad
  have hnon : 0 ≤ C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
          (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ))) := by
    have := targetDensity_nonneg A
    positivity
  have hh : 0 < h := by
    have hpos : (0:ℝ) < h := lt_of_le_of_lt hnon hbad
    exact_mod_cast hpos
  have hM' : h ≤ M := by simpa [h] using card_le_univ H
  have hJ' : k ≤ J := by
    obtain ⟨s,hs⟩ := card_pos.mp hh
    have hs' := (mem_filter.mp hs).2
    have hc := card_le_univ (hitLists (fun j => liftedTarget (q j) (A j)) π s)
    simp only [Fintype.card_fin] at hc
    omega
  have he : π ∈ incidenceFailure q p d C k h := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,A,hA,?_,hbad⟩
    rw [mem_manyRowsEvent]
  apply hπ
  apply mem_biUnion.mpr
  refine ⟨k-k0,mem_range.mpr (by omega),mem_biUnion.mpr ?_⟩
  refine ⟨h-1,mem_range.mpr (by omega),?_⟩
  simpa only [Nat.add_sub_of_le hk, Nat.sub_add_cancel (by omega : 1 ≤ h)] using he

#print axioms allIncidenceFailure_mass
#print axioms incidence_good_of_not_failure
end
end RosWeighted
