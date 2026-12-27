import LPChunks.BalanceIntegration

open scoped BigOperators

namespace PTInterlace

/-- Every slot of a minimum on a fixed-parameter slice is a minimum in that slot. -/
theorem balance_slice_component_min {M d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R alpha D : ℝ) (ha : 0 < alpha)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (hmin : IsMinOn (balanceObjective target alpha D)
      (balanceFeasible a Q L R ∩
        {w : (Fin M → ℝ) × (ι → Fin d → ℝ) | w.1 = z.1}) z)
    (i : ι) (x : Fin d → ℝ)
    (hx : (∑ l, (x l)^2) ≤ (L i)^2)
    (hm : (∑ j : Fin M,
      |z.1 j * (∑ l : Fin d, a j l * x l)| ^ Q i) ≤ (L i * R) ^ Q i) :
    balanceDistance (target i) (z.2 i) ≤ balanceDistance (target i) x := by
  let w : (Fin M → ℝ) × (ι → Fin d → ℝ) := (z.1, Function.update z.2 i x)
  have hw : w ∈ balanceFeasible a Q L R :=
    balance_replace_feasible a Q L R z hz i x hx hm
  have hwSlice : w ∈ balanceFeasible a Q L R ∩
      {w : (Fin M → ℝ) × (ι → Fin d → ℝ) | w.1 = z.1} := ⟨hw, rfl⟩
  have h := hmin hwSlice
  let S : Finset ι := Finset.univ.erase i
  have hS : (∑ k ∈ S, balanceDistance (target k) (w.2 k)) =
      ∑ k ∈ S, balanceDistance (target k) (z.2 k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [w, Function.update_of_ne hki]
  have hzsum : (∑ k, balanceDistance (target k) (z.2 k)) =
      (∑ k ∈ S, balanceDistance (target k) (z.2 k)) +
        balanceDistance (target i) (z.2 i) := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hwsum : (∑ k, balanceDistance (target k) (w.2 k)) =
      (∑ k ∈ S, balanceDistance (target k) (z.2 k)) +
        balanceDistance (target i) x := by
    calc
      _ = (∑ k ∈ S, balanceDistance (target k) (w.2 k)) +
          balanceDistance (target i) (w.2 i) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      _ = _ := by rw [hS]; simp [w]
  change alpha * (∑ k, balanceDistance (target k) (z.2 k)) +
      D * (∑ j, (1 - z.1 j)) ≤
    alpha * (∑ k, balanceDistance (target k) (w.2 k)) +
      D * (∑ j, (1 - z.1 j)) at h
  rw [hzsum, hwsum] at h
  apply (mul_le_mul_left ha).mp
  linarith only [h]

/-- The radius constraint is inactive for each projection in the slice. -/
theorem balance_slice_moment_projection {M d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : Fin M → Fin d → ℝ)
    (target : ι → Fin d → ℝ) (Q L : ι → ℝ) (R alpha D : ℝ)
    (halpha : 0 < alpha) (hQ : ∀ i, 1 ≤ Q i) (hL : ∀ i, 2 ≤ L i)
    (hR : 0 ≤ R) (htarget : ∀ i, (∑ l, (target i l)^2) ≤ 1)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (hmin : IsMinOn (balanceObjective target alpha D)
      (balanceFeasible a Q L R ∩
        {w : (Fin M → ℝ) × (ι → Fin d → ℝ) | w.1 = z.1}) z)
    (i : ι) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    let b := e.symm (target i)
    let v := e.symm (z.2 i)
    ‖v‖ ≤ 1 ∧ ‖v‖ < L i ∧
      ‖b-v‖ = ⨅ w : momentSublevel (balanceLinearMap a z.1) (Q i)
        ((L i*R)^Q i), ‖b-(w : EuclideanSpace ℝ (Fin d))‖ := by
  dsimp only
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  let b := e.symm (target i)
  let v := e.symm (z.2 i)
  let C := momentSublevel (balanceLinearMap a z.1) (Q i) ((L i*R)^Q i) ∩
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (L i)
  have hb : ∀ l, b l = target i l := by
    intro l
    exact congrFun (e.apply_symm_apply (target i)) l
  have hvcoord : ∀ l, v l = z.2 i l := by
    intro l
    exact congrFun (e.apply_symm_apply (z.2 i)) l
  have hL0 : 0 ≤ L i := by linarith [hL i]
  have hbball : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [EuclideanSpace.closedBall_zero_eq 1 (by norm_num)]
    change (∑ l, (b l)^2) ≤ (1 : ℝ)^2
    simpa only [hb, one_pow] using htarget i
  have hb1 : ‖b‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hbball
  have hv : v ∈ C := by
    apply (balance_slot_membership a z.1 (Q i) (L i) R hL0 v).2
    simpa only [hvcoord, balanceMoment] using hz.2 i
  have hp : ‖b-v‖ = ⨅ w : C, ‖b-(w : EuclideanSpace ℝ (Fin d))‖ := by
    apply squared_min_to_metric_projection C b v hv
    intro w hw
    obtain ⟨hwr, hwm⟩ := (balance_slot_membership a z.1 (Q i) (L i) R hL0 w).1 hw
    have hs := balance_slice_component_min a target Q L R alpha D halpha z hz hmin i
      (fun l => w l) hwr hwm
    rw [← balanceDistance_euclidean b v,
      ← balanceDistance_euclidean b (w : EuclideanSpace ℝ (Fin d))]
    simpa only [hb, hvcoord] using hs
  exact interlace_moment_projection (balanceLinearMap a z.1) (Q i) R (L i)
    b v (hQ i) hR (hL i) hb1 hv hp

/-- Construct all the metric projections for a changed coordinate of
a balanced parameter. The objective comparison is inherited from the
original global minimum; no new global minimizing parameter is assumed. -/
theorem balance_coordinate_projected_family {M d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R B alpha D : ℝ)
    (halpha : 0 < alpha) (hQ : ∀ i, 1 ≤ Q i) (hL : ∀ i, 2 ≤ L i)
    (hB : ∀ i, L i ≤ B) (hR : 0 ≤ R)
    (htarget : ∀ i, (∑ l, (target i l)^2) ≤ 1)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (hmin : IsMinOn (balanceObjective target alpha D) (balanceFeasible a Q L R) z)
    (j : Fin M) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    ∃ w ∈ balanceFeasible a Q L R,
      w.1 = Function.update z.1 j u ∧
      alpha*(∑ i, ∑ l, (target i l-z.2 i l)^2) ≤
        alpha*(∑ i, ∑ l, (target i l-w.2 i l)^2)+D*(z.1 j-u) ∧
      ∀ i, ‖e.symm (w.2 i)‖ ≤ 1 ∧
        ‖e.symm (target i)-e.symm (w.2 i)‖ =
          ⨅ x : momentSublevel (balanceLinearMap a w.1) (Q i) ((L i*R)^Q i),
            ‖e.symm (target i)-(x : EuclideanSpace ℝ (Fin d))‖ := by
  classical
  dsimp only
  let theta := Function.update z.1 j u
  have htheta : ∀ k, 0 ≤ theta k ∧ theta k ≤ 1 := by
    intro k
    by_cases hk : k = j
    · subst k
      simpa [theta] using And.intro hu hu1
    · simpa [theta, Function.update_of_ne hk] using hz.1 k
  obtain ⟨w, hw, hm⟩ := balance_fixed_parameter_min_exists a target Q L
    R B alpha D theta (fun i => by linarith [hQ i])
    (fun i => by linarith [hL i]) hB hR htheta
  have htheta' : w.1 = theta := hw.2
  have hslice : IsMinOn (balanceObjective target alpha D)
      (balanceFeasible a Q L R ∩
        {v : (Fin M → ℝ) × (ι → Fin d → ℝ) | v.1 = w.1}) w := by
    rw [htheta']
    exact hm
  refine ⟨w, hw.1, htheta', ?_, ?_⟩
  · exact balance_joint_coordinate_comparison a target Q L R alpha D
      j u z w hmin hw.1 htheta'
  · intro i
    have hp := balance_slice_moment_projection a target Q L R alpha D
      halpha hQ hL hR htarget w hw.1 hslice i
    exact ⟨hp.1, hp.2.2⟩

#print axioms balance_slice_component_min
#print axioms balance_slice_moment_projection
#print axioms balance_coordinate_projected_family

end PTInterlace

