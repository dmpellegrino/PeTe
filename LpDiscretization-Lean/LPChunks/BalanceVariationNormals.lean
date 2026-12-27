import LPChunks.BalanceVariation
import LPChunks.Main11

open scoped BigOperators Topology

namespace PTInterlace

/-- Identify the concrete coordinate map with the row-weighted map used
in the abstract stability and inward comparison lemmas. -/
theorem balanceLinearMap_eq_rowWeightedMap {M d : ℕ}
    (a : Fin M → Fin d → ℝ) (theta : Fin M → ℝ) :
    balanceLinearMap a theta =
      rowWeightedMap (balanceLinearMap a (fun _ => 1)) theta := by
  apply LinearMap.ext
  intro x
  funext j
  change theta j * (∑ l : Fin d, a j l * x l) =
    theta j * (1 * (∑ l : Fin d, a j l * x l))
  rw [one_mul]

/-- The perturbed fixed-parameter slice supplies actual multipliers,
not merely projections. The original objective comparison is kept. -/
theorem balance_coordinate_normal_family {M d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R B alpha D : ℝ)
    (halpha : 0 < alpha) (hQ : ∀ i, 2 ≤ Q i) (hL : ∀ i, 2 ≤ L i)
    (hB : ∀ i, L i ≤ B) (hR : 0 < R)
    (htarget : ∀ i, (∑ l, (target i l)^2) ≤ 1)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (hmin : IsMinOn (balanceObjective target alpha D) (balanceFeasible a Q L R) z)
    (j : Fin M) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    ∃ w ∈ balanceFeasible a Q L R, ∃ mu : ι → ℝ,
      w.1 = Function.update z.1 j u ∧
      alpha*(∑ i, ∑ l, (target i l-z.2 i l)^2) ≤
        alpha*(∑ i, ∑ l, (target i l-w.2 i l)^2)+D*(z.1 j-u) ∧
      ∀ i,
        ‖e.symm (w.2 i)‖ ≤ 1 ∧
        (‖e.symm (target i)-e.symm (w.2 i)‖ =
          ⨅ x : momentSublevel (balanceLinearMap a w.1) (Q i) ((L i*R)^Q i),
            ‖e.symm (target i)-(x : EuclideanSpace ℝ (Fin d))‖) ∧
        (0 ≤ mu i ∧ mu i ≤ 1/(4*(L i*R)^Q i)) ∧
        innerₗ (EuclideanSpace ℝ (Fin d)) (e.symm (target i)-e.symm (w.2 i)) =
          mu i • momentGradient (balanceLinearMap a w.1) (Q i) (e.symm (w.2 i)) ∧
        mu i*(L i*R)^Q i = @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (e.symm (target i)-e.symm (w.2 i)) (e.symm (w.2 i)) ∧
        ((∑ k, |balanceLinearMap a w.1 (e.symm (w.2 i)) k|^Q i) <
          (L i*R)^Q i → mu i = 0) := by
  classical
  dsimp only
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  obtain ⟨w, hw, hup, hcmp, hproj⟩ :=
    balance_coordinate_projected_family a target Q L R B alpha D
      halpha (fun i => by linarith [hQ i]) hL hB hR.le htarget z hz hmin j u hu hu1
  have hnormal : ∀ i, ∃ m : ℝ,
      (0 ≤ m ∧ m ≤ 1/(4*(L i*R)^Q i)) ∧
      innerₗ (EuclideanSpace ℝ (Fin d)) (e.symm (target i)-e.symm (w.2 i)) =
        m • momentGradient (balanceLinearMap a w.1) (Q i) (e.symm (w.2 i)) ∧
      m*(L i*R)^Q i = @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (e.symm (target i)-e.symm (w.2 i)) (e.symm (w.2 i)) ∧
      ((∑ k, |balanceLinearMap a w.1 (e.symm (w.2 i)) k|^Q i) <
        (L i*R)^Q i → m = 0) := by
    intro i
    have hb : ‖e.symm (target i)‖ ≤ 1 := by
      have hball : e.symm (target i) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [EuclideanSpace.closedBall_zero_eq 1 (by norm_num)]
        change (∑ k, ((e.symm (target i)) k)^2) ≤ (1 : ℝ)^2
        have he : ∀ k, (e.symm (target i)) k = target i k :=
          fun k => congrFun (e.apply_symm_apply (target i)) k
        simpa only [he, one_pow] using htarget i
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hv : e.symm (w.2 i) ∈ momentSublevel (balanceLinearMap a w.1)
        (Q i) ((L i*R)^Q i) := by
      have he : ∀ k, (e.symm (w.2 i)) k = w.2 i k :=
        fun k => congrFun (e.apply_symm_apply (w.2 i)) k
      change (∑ k : Fin M, |w.1 k*(∑ l : Fin d, a k l*(e.symm (w.2 i)) l)|^Q i) ≤ _
      simpa only [he, balanceMoment] using (hw.2 i).2
    have hT : 0 < (L i*R)^Q i :=
      Real.rpow_pos_of_pos (mul_pos (by linarith [hL i]) hR) _
    obtain ⟨m, hcap, hn, hEuler, hi, _⟩ := moment_projection_multiplier
      (balanceLinearMap a w.1) (Q i) ((L i*R)^Q i)
      (e.symm (target i)) (e.symm (w.2 i)) (hQ i) hT hb hv (hproj i).2
    exact ⟨m, hcap, hn, hEuler, hi⟩
  choose mu hmu using hnormal
  refine ⟨w, hw, mu, hup, hcmp, ?_⟩
  intro i
  exact ⟨(hproj i).1, (hproj i).2, hmu i⟩

/-- Coordinate decreases tending to the original weight yield
convergence of the projections and their Euler multipliers. Only
eventual admissibility is required, so arbitrary extensions of
the selected family outside the inward interval do not matter. -/
theorem coordinate_projection_and_multiplier_tendsto
    {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ))
    (theta : Fin M → ℝ) (j : Fin M) (Q T : ℝ)
    (a v : E) (lam : ℝ) (l : Filter A)
    (u : A → ℝ) (V : A → E) (mu : A → ℝ)
    (hth : ∀ k, 0 ≤ theta k) (hj : 0 < theta j)
    (hQ : 1 ≤ Q) (hT : 0 < T) (ha : ‖a‖ ≤ 1)
    (hv : v ∈ momentSublevel (rowWeightedMap H theta) Q T)
    (hmv : ‖a-v‖ = ⨅ x : momentSublevel (rowWeightedMap H theta) Q T,
      ‖a-(x : E)‖)
    (he0 : lam*T = @inner ℝ E _ (a-v) v)
    (hu : Filter.Tendsto u l (𝓝 (theta j)))
    (hfamily : ∀ᶠ t in l,
      0 ≤ u t ∧ u t ≤ theta j ∧
      V t ∈ momentSublevel (rowWeightedMap H (Function.update theta j (u t))) Q T ∧
      (‖a-V t‖ = ⨅ x : momentSublevel
        (rowWeightedMap H (Function.update theta j (u t))) Q T, ‖a-(x : E)‖) ∧
      mu t*T = @inner ℝ E _ (a-V t) (V t)) :
    Filter.Tendsto V l (𝓝 v) ∧ Filter.Tendsto mu l (𝓝 lam) := by
  have hratio : Filter.Tendsto (fun t => u t/theta j) l (𝓝 1) := by
    have hh := hu.div_const (theta j)
    rw [div_self (ne_of_gt hj)] at hh
    exact hh
  have hbound : ∀ᶠ t in l, ‖V t-v‖^2 ≤ 4*(1-u t/theta j) := by
    filter_upwards [hfamily] with t ht
    obtain ⟨ht0, ht1, hvt, hmt, _⟩ := ht
    rw [norm_sub_rev]
    exact moment_projection_coordinate_stability H theta j (u t) Q T
      a v (V t) hth hj ht0 ht1 hQ hT.le ha hv hvt hmv hmt
  have hV := projection_tendsto_of_contraction l v V (fun t => u t/theta j) hratio hbound
  have hres : Filter.Tendsto (fun t => a-V t) l (𝓝 (a-v)) :=
    tendsto_const_nhds.sub hV
  have hpair : Filter.Tendsto (fun t => @inner ℝ E _ (a-V t) (V t)) l
      (𝓝 (@inner ℝ E _ (a-v) v)) := hres.inner hV
  have hvalue : @inner ℝ E _ (a-v) v / T = lam :=
    (multiplier_explicit a v T lam hT he0).symm
  have hlim : Filter.Tendsto (fun t : A => @inner ℝ E _ (a-V t) (V t)/T)
      l (𝓝 lam) := by
    rw [← hvalue]
    exact hpair.div_const T
  have hEq : (fun t : A => @inner ℝ E _ (a-V t) (V t)/T) =ᶠ[l] mu := by
    filter_upwards [hfamily] with t ht
    obtain ⟨_, _, _, _, hEuler⟩ := ht
    exact (multiplier_explicit a (V t) T (mu t) hT hEuler).symm
  exact ⟨hV, (Filter.tendsto_congr' hEq).1 hlim⟩

#print axioms balanceLinearMap_eq_rowWeightedMap
#print axioms balance_coordinate_normal_family
#print axioms coordinate_projection_and_multiplier_tendsto

end PTInterlace

