import LPChunks.Main08B
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- Close the geometric part of balancing: every slot of a joint
minimizer is a metric projection onto the actual moment sublevel,
without the Euclidean radius restriction. -/
theorem balance_joint_moment_projection {M d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : Fin M → Fin d → ℝ)
    (target : ι → Fin d → ℝ) (Q L : ι → ℝ) (R alpha D : ℝ)
    (halpha : 0 < alpha) (hQ : ∀ i, 1 ≤ Q i) (hL : ∀ i, 2 ≤ L i)
    (hR : 0 ≤ R) (htarget : ∀ i, (∑ l, (target i l)^2) ≤ 1)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (hmin : IsMinOn (balanceObjective target alpha D) (balanceFeasible a Q L R) z)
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
    have hs := balance_component_min a target Q L R alpha D halpha z hz hmin i
      (fun l => w l) hwr hwm
    rw [← balanceDistance_euclidean b v,
      ← balanceDistance_euclidean b (w : EuclideanSpace ℝ (Fin d))]
    simpa only [hb, hvcoord] using hs
  exact interlace_moment_projection (balanceLinearMap a z.1) (Q i) R (L i)
    b v (hQ i) hR (hL i) hb1 hv hp

#print axioms balance_joint_moment_projection

end PTInterlace

