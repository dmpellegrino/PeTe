import LPChunks.Main13B
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators Topology

/-- The precise finite-family column bound, from the unilateral
comparison at a balanced parameter. The moving multiplier convergence
and the comparison of total distances are stated as hypotheses, to
separate the analytic limit from existence of the family. -/
theorem interlace_column_of_inward_comparison
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ))
    (theta : Fin M → ℝ) (j : Fin M) (Q T : Fin N → ℝ)
    (a : Fin M → E) (v : Fin M → Fin N → E)
    (w : ℝ → Fin M → Fin N → E)
    (lam : Fin M → Fin N → ℝ) (mu : ℝ → Fin M → Fin N → ℝ)
    (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    (hth : 0 ≤ theta j) (hth1 : theta j ≤ 1)
    (hQ : ∀ m, 2 ≤ Q m)
    (hl : ∀ i m, 0 ≤ lam i m)
    (hv : ∀ i m, v i m ∈ momentSublevel (rowWeightedMap H theta) (Q m) (T m))
    (hn : ∀ i m, innerₗ E (a i-v i m) =
      lam i m • momentGradient (rowWeightedMap H theta) (Q m) (v i m))
    (hi : ∀ i m, (∑ k : Fin M, |rowWeightedMap H theta (v i m) k|^(Q m)) < T m →
      lam i m = 0)
    (hmu : ∀ i m, 0 < theta j →
      Filter.Tendsto (fun t => mu t i m) (𝓝[Set.Iio (0 : ℝ)] 0) (𝓝 (lam i m)))
    (hvar : ∀ t : ℝ, -theta j < t → t < 0 →
      (∀ i m, 0 ≤ mu t i m) ∧
      (∀ i m, w t i m ∈ momentSublevel
        (rowWeightedMap H (Function.update theta j (theta j+t))) (Q m) (T m)) ∧
      (∀ i m, innerₗ E (a i-w t i m) = mu t i m •
        momentGradient (rowWeightedMap H (Function.update theta j (theta j+t)))
          (Q m) (w t i m)) ∧
      (∀ i m, (∑ k : Fin M,
        |rowWeightedMap H (Function.update theta j (theta j+t)) (w t i m) k|^(Q m)) < T m →
        mu t i m = 0) ∧
      c*(∑ m, ∑ i, ‖a i-v i m‖^2/2) ≤
        c*(∑ m, ∑ i, ‖a i-w t i m‖^2/2)+D*(-t))
    (m : Fin N) :
    (∑ i, lam i m*|theta j*H (v i m) j|^(Q m)) ≤ D/c := by
  by_cases hz : theta j = 0
  · have hzero : (∑ i, lam i m*|theta j*H (v i m) j|^(Q m)) = 0 := by
      simp [hz, Real.zero_rpow (show Q m ≠ 0 by linarith [hQ m])]
    rw [hzero]
    exact div_nonneg hD hc.le
  have hp : 0 < theta j := lt_of_le_of_ne hth (Ne.symm hz)
  let l := 𝓝[Set.Iio (0 : ℝ)] (0 : ℝ)
  let coef := fun (t : ℝ) (i : Fin M) (k : Fin N) =>
    mu t i k*(((theta j+t)^(Q k)-theta j^(Q k))/t/Q k)*|H (v i k) j|^(Q k)
  have hlim : Filter.Tendsto (fun t => ∑ k, ∑ i, coef t i k) l
      (𝓝 (∑ k, ∑ i, lam i k*theta j^(Q k-1)*|H (v i k) j|^(Q k))) := by
    refine tendsto_finset_sum (Finset.univ : Finset (Fin N)) (fun k _ => ?_)
    refine tendsto_finset_sum (Finset.univ : Finset (Fin M)) (fun i _ => ?_)
    exact moment_inward_coefficient_tendsto H (v i k) j (theta j)
      (Q k) (lam i k) (fun t => mu t i k) hp (hQ k) (hmu i k hp)
  have hpos : ∀ᶠ t in l, -theta j < t := by
    have h : Set.Ioi (-theta j) ∈ 𝓝 (0 : ℝ) :=
      IsOpen.mem_nhds isOpen_Ioi (by simpa using neg_lt_zero.mpr hp)
    exact nhdsWithin_le_nhds h
  have hneg : ∀ᶠ t in l, t < 0 := self_mem_nhdsWithin
  have hb : ∀ᶠ t in l, (∑ k, ∑ i, coef t i k) ≤ D/c := by
    filter_upwards [hpos,hneg] with t ht ht'
    obtain ⟨hm,hw,hn',hi',hmin⟩ := hvar t ht ht'
    have hterm : ∀ i k, coef t i k ≤
        (‖a i-v i k‖^2/2-‖a i-w t i k‖^2/2)/(-t) := by
      intro i k
      have hh := moment_inward_improvement H theta j (theta j+t) (Q k) (T k)
        (lam i k) (mu t i k) (a i) (v i k) (w t i k) (hQ k)
        (by linarith only [ht]) (by linarith only [ht'])
        (hl i k) (hm i k) (hv i k) (hw i k) (hn i k) (hn' i k) (hi i k) (hi' i k)
      have he : theta j-(theta j+t) = -t := by ring
      rw [he] at hh
      have hquot : (theta j^(Q k)-(theta j+t)^(Q k))/(-t) =
          ((theta j+t)^(Q k)-theta j^(Q k))/t := by
        rw [div_neg, ← neg_div, neg_sub]
      rw [hquot] at hh
      exact hh
    have hsum : (∑ k, ∑ i, coef t i k) ≤
        ∑ k, ∑ i, (‖a i-v i k‖^2/2-‖a i-w t i k‖^2/2)/(-t) :=
      Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun i _ => hterm i k))
    have htotal : (∑ k, ∑ i, (‖a i-v i k‖^2/2-‖a i-w t i k‖^2/2)/(-t)) ≤ D/c := by
      calc
        _ = ∑ k : Fin N, ((∑ i : Fin M, ‖a i-v i k‖^2/2) -
            (∑ i : Fin M, ‖a i-w t i k‖^2/2))/(-t) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.sum_div, Finset.sum_sub_distrib]
        _ ≤ D/c := balance_inward_improvement
          (fun k : Fin N => ∑ i : Fin M, ‖a i-v i k‖^2/2)
          (fun k : Fin N => ∑ i : Fin M, ‖a i-w t i k‖^2/2)
          c D (-t) hc (neg_pos.mpr ht') hmin
    exact hsum.trans htotal
  have hs := le_of_tendsto hlim hb
  exact balance_column_weighted (theta j) (D/c) Q lam
    (fun i k => H (v i k) j) hth hth1 hQ hl hs m

/-- Normalization in the paper: c=1/(2J) and D=4/omega. -/
theorem interlace_column_constant (J omega : ℝ)
    (_hJ : 0 < J) (homega : 0 < omega) :
    (4/omega)/(1/(2*J)) = 8*J/omega := by
  field_simp [ne_of_gt _hJ, ne_of_gt homega]; ring

#print axioms interlace_column_of_inward_comparison
#print axioms interlace_column_constant

end PTInterlace

