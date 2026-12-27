import LPChunks.Main08
import LPChunks.Main10

open scoped BigOperators

namespace PTInterlace

/-! Assembly of the joint minimum and its concrete normal multipliers.
The column estimate under coordinate variations is still a separate obligation.
No existence of a minimizer or multiplier is assumed in the final theorem below.
-/

theorem balance_joint_objective_bound {M d : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R alpha D : ℝ)
    (hQ : ∀ i, 0 < Q i) (hL : ∀ i, 0 ≤ L i) (hR : 0 ≤ R)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hmin : IsMinOn (balanceObjective target alpha D) (balanceFeasible a Q L R) z) :
    balanceObjective target alpha D z ≤ alpha * (∑ i, ∑ l, (target i l)^2) := by
  have hzero : ((fun _ => 1), (fun _ _ => 0)) ∈ balanceFeasible a Q L R := by
    refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun i => ⟨?_, ?_⟩⟩
    · simpa using sq_nonneg (L i)
    · simpa [balanceMoment, Real.zero_rpow (ne_of_gt (hQ i))] using
        Real.rpow_nonneg (mul_nonneg (hL i) hR) (Q i)
  simpa [balanceObjective] using hmin hzero

theorem balance_joint_discard_bound {M d : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R alpha omega : ℝ)
    (hQ : ∀ i, 0 < Q i) (hL : ∀ i, 0 ≤ L i) (hR : 0 ≤ R)
    (halpha : 0 ≤ alpha) (homega : 0 < omega)
    (henergy : alpha * (∑ i, ∑ l, (target i l)^2) ≤ (M : ℝ)/2)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (hmin : IsMinOn (balanceObjective target alpha (4/omega))
      (balanceFeasible a Q L R) z) :
    (∑ j, (1-z.1 j)) ≤ omega*(M : ℝ)/8 ∧
      ((Finset.univ.filter (fun j => z.1 j < 1/2)).card : ℝ) ≤ omega*(M : ℝ)/4 := by
  classical
  have hb := (balance_joint_objective_bound a target Q L R alpha (4/omega)
    hQ hL hR z hmin).trans henergy
  have hnonneg : 0 ≤ alpha * (∑ i, ∑ l, (target i l-z.2 i l)^2) :=
    mul_nonneg halpha (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun l _ => sq_nonneg _)))
  have hp := balance_penalty z.1 omega
    (alpha * (∑ i, ∑ l, (target i l-z.2 i l)^2)) homega hnonneg hb
  exact ⟨hp, balance_discard_count z.1 omega (fun j => (hz.1 j).2) hp⟩

theorem balance_joint_normal_family {M d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R alpha D : ℝ)
    (halpha : 0 < alpha) (hQ : ∀ i, 2 ≤ Q i) (hL : ∀ i, 2 ≤ L i)
    (hR : 0 < R) (htarget : ∀ i, (∑ l, (target i l)^2) ≤ 1)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (hmin : IsMinOn (balanceObjective target alpha D) (balanceFeasible a Q L R) z) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    let H := balanceLinearMap a z.1
    ∃ lam : ι → ℝ, ∀ i,
      ‖e.symm (z.2 i)‖ ≤ 1 ∧
      (0 ≤ lam i ∧ lam i ≤ 1/(4*(L i*R)^Q i)) ∧
      innerₗ (EuclideanSpace ℝ (Fin d)) (e.symm (target i)-e.symm (z.2 i)) =
        lam i • momentGradient H (Q i) (e.symm (z.2 i)) ∧
      lam i*(L i*R)^Q i = @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (e.symm (target i)-e.symm (z.2 i)) (e.symm (z.2 i)) ∧
      ((∑ j, |H (e.symm (z.2 i)) j|^Q i) < (L i*R)^Q i → lam i = 0) := by
  classical
  dsimp only
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  have hnormal : ∀ i, ∃ lam : ℝ,
      ‖e.symm (z.2 i)‖ ≤ 1 ∧
      (0 ≤ lam ∧ lam ≤ 1/(4*(L i*R)^Q i)) ∧
      innerₗ (EuclideanSpace ℝ (Fin d)) (e.symm (target i)-e.symm (z.2 i)) =
        lam • momentGradient (balanceLinearMap a z.1) (Q i) (e.symm (z.2 i)) ∧
      lam*(L i*R)^Q i = @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (e.symm (target i)-e.symm (z.2 i)) (e.symm (z.2 i)) ∧
      ((∑ j, |balanceLinearMap a z.1 (e.symm (z.2 i)) j|^Q i) <
        (L i*R)^Q i → lam = 0) := by
    intro i
    have hp := balance_joint_moment_projection a target Q L R alpha D halpha
      (fun k => by linarith [hQ k]) hL hR.le htarget z hz hmin i
    have hc : ∀ l, (e.symm (z.2 i)) l = z.2 i l :=
      fun l => congrFun (e.apply_symm_apply (z.2 i)) l
    have hb : ‖e.symm (target i)‖ ≤ 1 := by
      have hbball : e.symm (target i) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [EuclideanSpace.closedBall_zero_eq 1 (by norm_num)]
        change (∑ l, ((e.symm (target i)) l)^2) ≤ (1 : ℝ)^2
        have hbc : ∀ l, (e.symm (target i)) l = target i l :=
          fun l => congrFun (e.apply_symm_apply (target i)) l
        simpa only [hbc, one_pow] using htarget i
      simpa [Metric.mem_closedBall, dist_zero_right] using hbball
    have hv : e.symm (z.2 i) ∈ momentSublevel (balanceLinearMap a z.1)
        (Q i) ((L i*R)^Q i) := by
      change (∑ j, |z.1 j*(∑ l, a j l*(e.symm (z.2 i)) l)|^Q i) ≤ _
      simpa only [hc, balanceMoment] using (hz.2 i).2
    have hT : 0 < (L i*R)^Q i := Real.rpow_pos_of_pos
      (mul_pos (by linarith [hL i]) hR) _
    obtain ⟨lam, hcap, hn, he, hi, _⟩ := moment_projection_multiplier
      (balanceLinearMap a z.1) (Q i) ((L i*R)^Q i)
      (e.symm (target i)) (e.symm (z.2 i)) (hQ i) hT hb hv hp.2.2
    exact ⟨lam, hp.1, hcap, hn, he, hi⟩
  choose lam hlam using hnormal
  exact ⟨lam, hlam⟩

/-- Jointly construct a balanced parameter and all normal multipliers.
This discharges the existence and discard obligations, but does not claim
the column bound or the complete interlaced-projections lemma. -/
theorem balance_joint_minimum_with_normals {M d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R B alpha omega : ℝ)
    (halpha : 0 < alpha) (homega : 0 < omega)
    (hQ : ∀ i, 2 ≤ Q i) (hL : ∀ i, 2 ≤ L i) (hB : ∀ i, L i ≤ B)
    (hR : 0 < R) (htarget : ∀ i, (∑ l, (target i l)^2) ≤ 1)
    (henergy : alpha * (∑ i, ∑ l, (target i l)^2) ≤ (M : ℝ)/2) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    ∃ z ∈ balanceFeasible a Q L R, ∃ lam : ι → ℝ,
      IsMinOn (balanceObjective target alpha (4/omega)) (balanceFeasible a Q L R) z ∧
      (∑ j, (1-z.1 j)) ≤ omega*(M : ℝ)/8 ∧
      ((Finset.univ.filter (fun j => z.1 j < 1/2)).card : ℝ) ≤ omega*(M : ℝ)/4 ∧
      ∀ i, ‖e.symm (z.2 i)‖ ≤ 1 ∧
        (0 ≤ lam i ∧ lam i ≤ 1/(4*(L i*R)^Q i)) ∧
        innerₗ (EuclideanSpace ℝ (Fin d)) (e.symm (target i)-e.symm (z.2 i)) =
          lam i • momentGradient (balanceLinearMap a z.1) (Q i) (e.symm (z.2 i)) ∧
        lam i*(L i*R)^Q i = @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (e.symm (target i)-e.symm (z.2 i)) (e.symm (z.2 i)) ∧
        ((∑ j, |balanceLinearMap a z.1 (e.symm (z.2 i)) j|^Q i) <
          (L i*R)^Q i → lam i = 0) := by
  classical
  dsimp only
  obtain ⟨z, hz, hmin⟩ := balance_joint_min_exists a target Q L R B alpha (4/omega)
    (fun i => by linarith [hQ i]) (fun i => by linarith [hL i]) hB hR.le
  obtain ⟨lam, hlam⟩ := balance_joint_normal_family a target Q L R alpha (4/omega)
    halpha hQ hL hR htarget z hz hmin
  have hp := balance_joint_discard_bound a target Q L R alpha omega
    (fun i => by linarith [hQ i]) (fun i => by linarith [hL i]) hR.le
    halpha.le homega henergy z hz hmin
  exact ⟨z, hz, lam, hmin, hp.1, hp.2, hlam⟩

#print axioms balance_joint_objective_bound
#print axioms balance_joint_discard_bound
#print axioms balance_joint_normal_family
#print axioms balance_joint_minimum_with_normals



/-- A fixed-parameter slice of the compact joint feasible set.  This
is the optimization domain used when a balancing coordinate varies. -/
theorem balance_fixed_parameter_min_exists {M d : ℕ} {ι : Type*}
    [Fintype ι] (a : Fin M → Fin d → ℝ)
    (target : ι → Fin d → ℝ) (Q L : ι → ℝ)
    (R B alpha D : ℝ) (theta : Fin M → ℝ)
    (hQ : ∀ i, 0 < Q i) (hL : ∀ i, 0 ≤ L i)
    (hB : ∀ i, L i ≤ B) (hR : 0 ≤ R)
    (htheta : ∀ j, 0 ≤ theta j ∧ theta j ≤ 1) :
    ∃ z ∈ balanceFeasible a Q L R ∩
        {z : (Fin M → ℝ) × (ι → Fin d → ℝ) | z.1 = theta},
      IsMinOn (balanceObjective target alpha D)
        (balanceFeasible a Q L R ∩
          {z : (Fin M → ℝ) × (ι → Fin d → ℝ) | z.1 = theta}) z := by
  let S := balanceFeasible a Q L R ∩
    {z : (Fin M → ℝ) × (ι → Fin d → ℝ) | z.1 = theta}
  have hc : IsCompact S := (balanceFeasible_compact a Q L R B
    (fun i => (hQ i).le) hL hB).inter_right
    (isClosed_eq continuous_fst continuous_const)
  have hn : S.Nonempty := by
    refine ⟨(theta, fun _ _ => 0), ?_⟩
    refine ⟨⟨htheta, fun i => ⟨?_, ?_⟩⟩, rfl⟩
    · simpa using sq_nonneg (L i)
    · simpa [balanceMoment, Real.zero_rpow (ne_of_gt (hQ i))] using
        Real.rpow_nonneg (mul_nonneg (hL i) hR) (Q i)
  exact hc.exists_isMinOn hn
    (balanceObjective_continuous (M := M) target alpha D).continuousOn

/-- The exact change in the penalty for a single coordinate update.
All other coordinates cancel, independently of the dimension. -/
theorem balance_coordinate_penalty_change {M : ℕ}
    (theta : Fin M → ℝ) (j : Fin M) (u : ℝ) :
    (∑ k, (1-Function.update theta j u k)) -
      (∑ k, (1-theta k)) = theta j-u := by
  classical
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp only [Function.update_self]
    ring
  · intro k _ hk
    simp [Function.update_of_ne hk]
  · simp

/-- Comparing the joint minimum to a point in the perturbed slice
gives the exact distance budget required by inward optimality. -/
theorem balance_joint_coordinate_comparison {M d : ℕ} {ι : Type*}
    [Fintype ι] (a : Fin M → Fin d → ℝ)
    (target : ι → Fin d → ℝ) (Q L : ι → ℝ)
    (R alpha D : ℝ) (j : Fin M) (u : ℝ)
    (z w : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hmin : IsMinOn (balanceObjective target alpha D)
      (balanceFeasible a Q L R) z)
    (hw : w ∈ balanceFeasible a Q L R)
    (hupdate : w.1 = Function.update z.1 j u) :
    alpha*(∑ i, ∑ l, (target i l-z.2 i l)^2) ≤
      alpha*(∑ i, ∑ l, (target i l-w.2 i l)^2)+D*(z.1 j-u) := by
  have h := hmin hw
  change alpha*(∑ i, ∑ l, (target i l-z.2 i l)^2)+D*(∑ k, (1-z.1 k)) ≤
    alpha*(∑ i, ∑ l, (target i l-w.2 i l)^2)+D*(∑ k, (1-w.1 k)) at h
  have hp : (∑ k, (1-w.1 k)) = (∑ k, (1-z.1 k))+(z.1 j-u) := by
    rw [hupdate]
    linarith only [balance_coordinate_penalty_change z.1 j u]
  rw [hp, mul_add D] at h
  linarith only [h]

#print axioms balance_fixed_parameter_min_exists
#print axioms balance_coordinate_penalty_change
#print axioms balance_joint_coordinate_comparison

end PTInterlace

