import LPChunks.BalanceVariationNormals
import LPChunks.Main13

open scoped BigOperators Topology

namespace PTInterlace

/-- Data for one admissible inward perturbation of a weight. This
packages pointwise minimizers; no continuity of the selection is assumed. -/
structure InwardFamilyData {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M N : ℕ}
    (H : E →ₗ[ℝ] (Fin M → ℝ)) (theta : Fin M → ℝ)
    (j : Fin M) (Q T : Fin N → ℝ) (a : Fin M → E)
    (v : Fin M → Fin N → E) (c D t : ℝ)
    (w : Fin M → Fin N → E) (mu : Fin M → Fin N → ℝ) : Prop where
  nonneg : ∀ i m, 0 ≤ mu i m
  feasible : ∀ i m, w i m ∈ momentSublevel
    (rowWeightedMap H (Function.update theta j (theta j+t))) (Q m) (T m)
  projection : ∀ i m,
    ‖a i-w i m‖ = ⨅ x : momentSublevel
      (rowWeightedMap H (Function.update theta j (theta j+t))) (Q m) (T m),
      ‖a i-(x : E)‖
  normal : ∀ i m, innerₗ E (a i-w i m) = mu i m •
    momentGradient (rowWeightedMap H (Function.update theta j (theta j+t)))
      (Q m) (w i m)
  euler : ∀ i m, mu i m*T m = @inner ℝ E _ (a i-w i m) (w i m)
  inactive : ∀ i m, (∑ k : Fin M,
    |rowWeightedMap H (Function.update theta j (theta j+t)) (w i m) k|^(Q m)) <
      T m → mu i m = 0
  comparison : c*(∑ m, ∑ i, ‖a i-v i m‖^2/2) ≤
    c*(∑ m, ∑ i, ‖a i-w i m‖^2/2)+D*(-t)

/-- The column bound follows from pointwise existence of the inward
minimizers and their normal equations. Select a total family by choice,
derive its one-sided multiplier convergence, and apply the column lemma.
No regularity of the selection and no convergence hypothesis are needed. -/
theorem interlace_column_from_local_families
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ))
    (theta : Fin M → ℝ) (j : Fin M) (Q T : Fin N → ℝ)
    (a : Fin M → E) (v : Fin M → Fin N → E)
    (lam : Fin M → Fin N → ℝ) (c D : ℝ)
    (hc : 0 < c) (hD : 0 ≤ D) (hth : ∀ k, 0 ≤ theta k)
    (hth1 : theta j ≤ 1) (hQ : ∀ m, 2 ≤ Q m) (hT : ∀ m, 0 < T m)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hl : ∀ i m, 0 ≤ lam i m)
    (hv : ∀ i m, v i m ∈ momentSublevel (rowWeightedMap H theta) (Q m) (T m))
    (hproj : ∀ i m, ‖a i-v i m‖ =
      ⨅ x : momentSublevel (rowWeightedMap H theta) (Q m) (T m), ‖a i-(x : E)‖)
    (hn : ∀ i m, innerₗ E (a i-v i m) =
      lam i m • momentGradient (rowWeightedMap H theta) (Q m) (v i m))
    (he : ∀ i m, lam i m*T m = @inner ℝ E _ (a i-v i m) (v i m))
    (hi : ∀ i m, (∑ k : Fin M, |rowWeightedMap H theta (v i m) k|^(Q m)) <
      T m → lam i m = 0)
    (hlocal : ∀ t : ℝ, -theta j < t → t < 0 →
      ∃ (w : Fin M → Fin N → E) (mu : Fin M → Fin N → ℝ),
        InwardFamilyData H theta j Q T a v c D t w mu)
    (m : Fin N) :
    (∑ i, lam i m * |theta j*H (v i m) j|^(Q m)) ≤ D/c := by
  classical
  have htotal : ∀ t : ℝ, ∃ (w : Fin M → Fin N → E) (mu : Fin M → Fin N → ℝ),
      -theta j < t → t < 0 → InwardFamilyData H theta j Q T a v c D t w mu := by
    intro t
    by_cases ht : -theta j < t ∧ t < 0
    · obtain ⟨w, mu, hw⟩ := hlocal t ht.1 ht.2
      exact ⟨w, mu, fun _ _ => hw⟩
    · exact ⟨v, lam, fun h1 h2 => (ht ⟨h1,h2⟩).elim⟩
  choose w mu hsel using htotal
  have hmu : ∀ i k, 0 < theta j →
      Filter.Tendsto (fun t => mu t i k) (𝓝[Set.Iio (0 : ℝ)] 0) (𝓝 (lam i k)) := by
    intro i k hj
    let l := 𝓝[Set.Iio (0 : ℝ)] (0 : ℝ)
    have hpos : ∀ᶠ t in l, -theta j < t := by
      have h : Set.Ioi (-theta j) ∈ 𝓝 (0 : ℝ) :=
        IsOpen.mem_nhds isOpen_Ioi (neg_lt_zero.mpr hj)
      exact nhdsWithin_le_nhds h
    have hneg : ∀ᶠ t in l, t < 0 := self_mem_nhdsWithin
    have hu : Filter.Tendsto (fun t : ℝ => theta j+t) l (𝓝 (theta j)) := by
      have hconst : Filter.Tendsto (fun _ : ℝ => theta j) l (𝓝 (theta j)) :=
        tendsto_const_nhds
      have hid : Filter.Tendsto (fun t : ℝ => t) l (𝓝 (0 : ℝ)) :=
        show Filter.map (fun t : ℝ => t) l ≤ 𝓝 (0 : ℝ) from
          by simpa only [Filter.map_id] using (show l ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
      simpa only [add_zero] using hconst.add hid
    have hfamily : ∀ᶠ t in l,
        0 ≤ theta j+t ∧ theta j+t ≤ theta j ∧
        w t i k ∈ momentSublevel
          (rowWeightedMap H (Function.update theta j (theta j+t))) (Q k) (T k) ∧
        (‖a i-w t i k‖ = ⨅ x : momentSublevel
          (rowWeightedMap H (Function.update theta j (theta j+t))) (Q k) (T k),
          ‖a i-(x : E)‖) ∧
        mu t i k*T k = @inner ℝ E _ (a i-w t i k) (w t i k) := by
      filter_upwards [hpos,hneg] with t ht ht'
      have hs := hsel t ht ht'
      exact ⟨by linarith only [ht], by linarith only [ht'],
        hs.feasible i k, hs.projection i k, hs.euler i k⟩
    exact (coordinate_projection_and_multiplier_tendsto H theta j (Q k) (T k)
      (a i) (v i k) (lam i k) l (fun t => theta j+t) (fun t => w t i k)
      (fun t => mu t i k) hth hj (by linarith [hQ k]) (hT k)
      (ha i) (hv i k) (hproj i k) (he i k) hu hfamily).2
  exact interlace_column_of_inward_comparison H theta j Q T a v w lam mu c D
    hc hD (hth j) hth1 hQ hl hv hn hi hmu
    (fun t ht ht' => by
      have hs := hsel t ht ht'
      exact ⟨hs.nonneg, hs.feasible, hs.normal, hs.inactive, hs.comparison⟩) m

#print axioms interlace_column_from_local_families


/-- Product indexing converts the coordinate objective into twice
the sum of half-squared Hilbert distances. -/
theorem balance_product_half_squared_sum {M N d : ℕ}
    (b : Fin M → Fin d → ℝ) (v : (Fin M × Fin N) → Fin d → ℝ) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    (∑ s : Fin M × Fin N, ∑ l : Fin d, (b s.1 l-v s l)^2) =
      2*(∑ m : Fin N, ∑ i : Fin M, ‖e.symm (b i)-e.symm (v (i,m))‖^2/2) := by
  dsimp only
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  have hterm (i : Fin M) (m : Fin N) :
      (∑ l : Fin d, (b i l-v (i,m) l)^2) =
        2*(‖e.symm (b i)-e.symm (v (i,m))‖^2/2) := by
    have hb : ∀ l, (e.symm (b i)) l = b i l :=
      fun l => congrFun (e.apply_symm_apply (b i)) l
    have hv : ∀ l, (e.symm (v (i,m))) l = v (i,m) l :=
      fun l => congrFun (e.apply_symm_apply (v (i,m))) l
    have he : (∑ l : Fin d, (b i l-v (i,m) l)^2) =
        ‖e.symm (b i)-e.symm (v (i,m))‖^2 := by
      simpa only [balanceDistance, hb, hv] using
        (balanceDistance_euclidean (e.symm (b i)) (e.symm (v (i,m))))
    rw [he]
    ring
  calc
    _ = ∑ m : Fin N, ∑ i : Fin M, ∑ l : Fin d, (b i l-v (i,m) l)^2 :=
      Fintype.sum_prod_type_right (fun s : Fin M × Fin N =>
        ∑ l : Fin d, (b s.1 l-v s l)^2)
    _ = ∑ m : Fin N, ∑ i : Fin M,
          2*(‖e.symm (b i)-e.symm (v (i,m))‖^2/2) :=
      Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun i _ => hterm i m))
    _ = _ := by
      simp only [Finset.mul_sum]
      rfl

/-- Instantiate pointwise inward data from the coordinate minimum.
No additional optimality or continuity assumption is used. -/
theorem balance_concrete_inward_family {M N d : ℕ}
    (a b : Fin M → Fin d → ℝ) (Q L : Fin N → ℝ)
    (R B alpha D : ℝ)
    (halpha : 0 < alpha) (hQ : ∀ m, 2 ≤ Q m) (hL : ∀ m, 2 ≤ L m)
    (hB : ∀ m, L m ≤ B) (hR : 0 < R)
    (hb : ∀ i, (∑ l, (b i l)^2) ≤ 1)
    (z : (Fin M → ℝ) × ((Fin M × Fin N) → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a (fun s => Q s.2) (fun s => L s.2) R)
    (hmin : IsMinOn (balanceObjective (fun s : Fin M × Fin N => b s.1) alpha D)
      (balanceFeasible a (fun s => Q s.2) (fun s => L s.2) R) z)
    (j : Fin M) (t : ℝ) (ht : -z.1 j < t) (ht' : t < 0) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    ∃ (w : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (mu : Fin M → Fin N → ℝ),
      InwardFamilyData (balanceLinearMap a (fun _ => 1)) z.1 j Q
        (fun m => (L m*R)^Q m) (fun i => e.symm (b i))
        (fun i m => e.symm (z.2 (i,m))) (2*alpha) D t w mu := by
  classical
  dsimp only
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  have hu : 0 ≤ z.1 j+t := by linarith only [ht]
  have hu1 : z.1 j+t ≤ 1 := by linarith only [ht', (hz.1 j).2]
  obtain ⟨w, hw, mu, hup, hcmp, hdata⟩ := balance_coordinate_normal_family
    a (fun s : Fin M × Fin N => b s.1) (fun s : Fin M × Fin N => Q s.2)
    (fun s : Fin M × Fin N => L s.2) R B alpha D
    halpha (fun s => hQ s.2) (fun s => hL s.2) (fun s => hB s.2)
    hR (fun s => hb s.1) z hz hmin j (z.1 j+t) hu hu1
  have hmap : balanceLinearMap a w.1 =
      rowWeightedMap (balanceLinearMap a (fun _ => 1))
        (Function.update z.1 j (z.1 j+t)) := by
    rw [← hup]
    exact balanceLinearMap_eq_rowWeightedMap a w.1
  refine ⟨fun i m => e.symm (w.2 (i,m)), fun i m => mu (i,m), ?_⟩
  constructor
  · intro i m
    exact (hdata (i,m)).2.2.1.1
  · intro i m
    rw [← hmap]
    have hc : ∀ l, (e.symm (w.2 (i,m))) l = w.2 (i,m) l :=
      fun l => congrFun (e.apply_symm_apply (w.2 (i,m))) l
    change (∑ k : Fin M, |w.1 k*(∑ l : Fin d, a k l*(e.symm (w.2 (i,m))) l)|^Q m) ≤ _
    simpa only [hc, balanceMoment] using (hw.2 (i,m)).2
  · intro i m
    rw [← hmap]
    exact (hdata (i,m)).2.1
  · intro i m
    rw [← hmap]
    exact (hdata (i,m)).2.2.2.1
  · intro i m
    exact (hdata (i,m)).2.2.2.2.1
  · intro i m
    rw [← hmap]
    exact (hdata (i,m)).2.2.2.2.2
  · change alpha*(∑ s : Fin M × Fin N, ∑ l : Fin d, (b s.1 l-z.2 s l)^2) ≤
        alpha*(∑ s : Fin M × Fin N, ∑ l : Fin d, (b s.1 l-w.2 s l)^2)+
          D*(z.1 j-(z.1 j+t)) at hcmp
    have hzsum := balance_product_half_squared_sum b z.2
    have hwsum := balance_product_half_squared_sum b w.2
    rw [hzsum, hwsum] at hcmp
    have hchange : z.1 j-(z.1 j+t) = -t := by ring
    rw [hchange] at hcmp
    calc
      _ = alpha*(2*(∑ m : Fin N, ∑ i : Fin M,
          ‖e.symm (b i)-e.symm (z.2 (i,m))‖^2/2)) := by ring
      _ ≤ alpha*(2*(∑ m : Fin N, ∑ i : Fin M,
          ‖e.symm (b i)-e.symm (w.2 (i,m))‖^2/2))+D*(-t) := hcmp
      _ = _ := by ring

#print axioms balance_product_half_squared_sum
#print axioms balance_concrete_inward_family


/-- At the actual joint minimum, the original normal multipliers
satisfy the column budget. The local families, their convergence,
and the objective comparison are all supplied by preceding lemmas. -/
theorem balance_joint_normal_column_bound {M N d : ℕ}
    (a b : Fin M → Fin d → ℝ) (Q L : Fin N → ℝ)
    (R B alpha D : ℝ)
    (halpha : 0 < alpha) (hD : 0 ≤ D)
    (hQ : ∀ m, 2 ≤ Q m) (hL : ∀ m, 2 ≤ L m)
    (hB : ∀ m, L m ≤ B) (hR : 0 < R)
    (hb : ∀ i, (∑ l, (b i l)^2) ≤ 1)
    (z : (Fin M → ℝ) × ((Fin M × Fin N) → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a (fun s => Q s.2) (fun s => L s.2) R)
    (hmin : IsMinOn (balanceObjective (fun s : Fin M × Fin N => b s.1) alpha D)
      (balanceFeasible a (fun s => Q s.2) (fun s => L s.2) R) z) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    let H := balanceLinearMap a z.1
    ∃ lam : (Fin M × Fin N) → ℝ,
      (∀ s, ‖e.symm (z.2 s)‖ ≤ 1 ∧
        (0 ≤ lam s ∧ lam s ≤ 1/(4*(L s.2*R)^Q s.2)) ∧
        innerₗ (EuclideanSpace ℝ (Fin d)) (e.symm (b s.1)-e.symm (z.2 s)) =
          lam s • momentGradient H (Q s.2) (e.symm (z.2 s)) ∧
        lam s*(L s.2*R)^Q s.2 = @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (e.symm (b s.1)-e.symm (z.2 s)) (e.symm (z.2 s)) ∧
        ((∑ k, |H (e.symm (z.2 s)) k|^Q s.2) < (L s.2*R)^Q s.2 →
          lam s = 0)) ∧
      ∀ j m, (∑ i, lam (i,m) * |H (e.symm (z.2 (i,m))) j|^Q m) ≤ D/(2*alpha) := by
  classical
  dsimp only
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  let H0 := balanceLinearMap a (fun _ => 1)
  have hmap : balanceLinearMap a z.1 = rowWeightedMap H0 z.1 :=
    balanceLinearMap_eq_rowWeightedMap a z.1
  obtain ⟨lam, hlam⟩ := balance_joint_normal_family
    a (fun s : Fin M × Fin N => b s.1) (fun s : Fin M × Fin N => Q s.2)
    (fun s : Fin M × Fin N => L s.2) R alpha D halpha
    (fun s => hQ s.2) (fun s => hL s.2) hR (fun s => hb s.1) z hz hmin
  refine ⟨lam, hlam, ?_⟩
  have ha : ∀ i, ‖e.symm (b i)‖ ≤ 1 := by
    intro i
    have hball : e.symm (b i) ∈ Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [EuclideanSpace.closedBall_zero_eq 1 (by norm_num)]
      change (∑ l, ((e.symm (b i)) l)^2) ≤ (1 : ℝ)^2
      have hc : ∀ l, (e.symm (b i)) l = b i l :=
        fun l => congrFun (e.apply_symm_apply (b i)) l
      simpa only [hc, one_pow] using hb i
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  have hv : ∀ i m, e.symm (z.2 (i,m)) ∈
      momentSublevel (rowWeightedMap H0 z.1) (Q m) ((L m*R)^Q m) := by
    intro i m
    rw [← hmap]
    have hc : ∀ l, (e.symm (z.2 (i,m))) l = z.2 (i,m) l :=
      fun l => congrFun (e.apply_symm_apply (z.2 (i,m))) l
    change (∑ k : Fin M, |z.1 k*(∑ l : Fin d, a k l*(e.symm (z.2 (i,m))) l)|^Q m) ≤ _
    simpa only [hc, balanceMoment] using (hz.2 (i,m)).2
  have hp : ∀ i m, ‖e.symm (b i)-e.symm (z.2 (i,m))‖ =
      ⨅ x : momentSublevel (rowWeightedMap H0 z.1) (Q m) ((L m*R)^Q m),
        ‖e.symm (b i)-(x : EuclideanSpace ℝ (Fin d))‖ := by
    intro i m
    rw [← hmap]
    exact (balance_joint_moment_projection
      a (fun s : Fin M × Fin N => b s.1) (fun s : Fin M × Fin N => Q s.2)
      (fun s : Fin M × Fin N => L s.2) R alpha D halpha
      (fun s => by linarith [hQ s.2]) (fun s => hL s.2) hR.le
      (fun s => hb s.1) z hz hmin (i,m)).2.2
  intro j m
  have hcol := interlace_column_from_local_families H0 z.1 j Q
    (fun k => (L k*R)^Q k) (fun i => e.symm (b i))
    (fun i k => e.symm (z.2 (i,k))) (fun i k => lam (i,k)) (2*alpha) D
    (mul_pos (by norm_num) halpha) hD
    (fun k => (hz.1 k).1) (hz.1 j).2 hQ
    (fun k => Real.rpow_pos_of_pos (mul_pos (by linarith [hL k]) hR) _)
    ha (fun i k => (hlam (i,k)).2.1.1) hv hp
    (fun i k => by
      rw [← hmap]
      exact (hlam (i,k)).2.2.1)
    (fun i k => (hlam (i,k)).2.2.2.1)
    (fun i k => by
      rw [← hmap]
      exact (hlam (i,k)).2.2.2.2)
    (fun t ht ht' => balance_concrete_inward_family a b Q L R B alpha D
      halpha hQ hL hB hR hb z hz hmin j t ht ht') m
  rw [hmap]
  exact hcol

#print axioms balance_joint_normal_column_bound


/-- The normalization of the manuscript, with exactly 2J levels:
comparison with zero bounds the energy by M/2. -/
theorem balance_manuscript_energy {M d J : ℕ} (hJ : 0 < J)
    (b : Fin M → Fin d → ℝ) (hb : ∀ i, (∑ l, (b i l)^2) ≤ 1) :
    (1/(4*(J : ℝ)))*(∑ s : Fin M × Fin (2*J), ∑ l, (b s.1 l)^2) ≤
      (M : ℝ)/2 := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hs : (∑ s : Fin M × Fin (2*J), ∑ l, (b s.1 l)^2) ≤
      (M : ℝ)*(2*(J : ℝ)) := by
    calc
      _ ≤ ∑ _s : Fin M × Fin (2*J), (1 : ℝ) :=
        Finset.sum_le_sum (fun s _ => hb s.1)
      _ = _ := by simp [Fintype.card_prod, Nat.cast_mul, mul_assoc]
  calc
    _ ≤ (1/(4*(J : ℝ)))*((M : ℝ)*(2*(J : ℝ))) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      field_simp [ne_of_gt hJr]; ring

/-- Existence of the balancing data with the manuscript's exact
normalization, including the discard estimate and all column budgets.
No minimizing parameter or normal family is assumed to exist. -/
theorem balance_manuscript_normal_columns {M d J : ℕ} (hJ : 0 < J)
    (a b : Fin M → Fin d → ℝ) (Q L : Fin (2*J) → ℝ)
    (R B omega : ℝ)
    (homega : 0 < omega) (hQ : ∀ m, 2 ≤ Q m)
    (hL : ∀ m, 2 ≤ L m) (hB : ∀ m, L m ≤ B) (hR : 0 < R)
    (hb : ∀ i, (∑ l, (b i l)^2) ≤ 1) :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
    ∃ z ∈ balanceFeasible a
        (fun s : Fin M × Fin (2*J) => Q s.2) (fun s => L s.2) R,
      ∃ lam : Fin M × Fin (2*J) → ℝ,
        IsMinOn
          (balanceObjective (fun s : Fin M × Fin (2*J) => b s.1)
            (1/(4*(J : ℝ))) (4/omega))
          (balanceFeasible a (fun s => Q s.2) (fun s => L s.2) R) z ∧
        (∑ j, (1-z.1 j)) ≤ omega*(M : ℝ)/8 ∧
        ((Finset.univ.filter (fun j => z.1 j < 1/2)).card : ℝ) ≤ omega*(M : ℝ)/4 ∧
        (∀ s, ‖e.symm (z.2 s)‖ ≤ 1 ∧
          (0 ≤ lam s ∧ lam s ≤ 1/(4*(L s.2*R)^Q s.2)) ∧
          innerₗ (EuclideanSpace ℝ (Fin d)) (e.symm (b s.1)-e.symm (z.2 s)) =
            lam s • momentGradient (balanceLinearMap a z.1) (Q s.2) (e.symm (z.2 s)) ∧
          lam s*(L s.2*R)^Q s.2 = @inner ℝ (EuclideanSpace ℝ (Fin d)) _
            (e.symm (b s.1)-e.symm (z.2 s)) (e.symm (z.2 s)) ∧
          ((∑ k, |balanceLinearMap a z.1 (e.symm (z.2 s)) k|^Q s.2) <
            (L s.2*R)^Q s.2 → lam s = 0)) ∧
        ∀ j m, (∑ i, lam (i,m) *
          |balanceLinearMap a z.1 (e.symm (z.2 (i,m))) j|^Q m) ≤ 8*(J : ℝ)/omega := by
  classical
  dsimp only
  let alpha : ℝ := 1/(4*(J : ℝ))
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have hD : 0 ≤ 4/omega := by positivity
  obtain ⟨z, hz, hmin⟩ := balance_joint_min_exists a
    (fun s : Fin M × Fin (2*J) => b s.1) (fun s : Fin M × Fin (2*J) => Q s.2)
    (fun s : Fin M × Fin (2*J) => L s.2) R B alpha (4/omega)
    (fun s => by linarith [hQ s.2]) (fun s => by linarith [hL s.2])
    (fun s => hB s.2) hR.le
  have henergy : alpha*(∑ s : Fin M × Fin (2*J), ∑ l, (b s.1 l)^2) ≤
      (M : ℝ)/2 := balance_manuscript_energy hJ b hb
  have hdiscard := balance_joint_discard_bound a
    (fun s : Fin M × Fin (2*J) => b s.1) (fun s : Fin M × Fin (2*J) => Q s.2)
    (fun s : Fin M × Fin (2*J) => L s.2) R alpha omega
    (fun s => by linarith [hQ s.2]) (fun s => by linarith [hL s.2])
    hR.le ha.le homega henergy z hz hmin
  obtain ⟨lam, hlam, hcol⟩ := balance_joint_normal_column_bound a b Q L
    R B alpha (4/omega) ha hD hQ hL hB hR hb z hz hmin
  refine ⟨z, hz, lam, hmin, hdiscard.1, hdiscard.2, hlam, ?_⟩
  have hnorm : 2*alpha = 1/(2*(J : ℝ)) := by
    dsimp [alpha]
    field_simp [ne_of_gt hJr]; ring
  have hc : (4/omega)/(2*alpha) = 8*(J : ℝ)/omega := by
    rw [hnorm]
    exact interlace_column_constant (J : ℝ) omega hJr homega
  intro j m
  exact (hcol j m).trans_eq hc

#print axioms balance_manuscript_energy
#print axioms balance_manuscript_normal_columns

end PTInterlace

