import LPChunks.Main08A
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- Coordinate squared distance is precisely the squared Hilbert norm
under the standard Euclidean coordinate equivalence. -/
theorem balanceDistance_euclidean {d : ℕ}
    (b x : EuclideanSpace ℝ (Fin d)) :
    balanceDistance (fun l => b l) (fun l => x l) = ‖b-x‖^2 := by
  have hnon : 0 ≤ ∑ l : Fin d, (b l-x l)^2 :=
    Finset.sum_nonneg (fun l _ => sq_nonneg (b l-x l))
  simp only [balanceDistance, EuclideanSpace.norm_eq, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnon]

/-- Convert a pointwise squared-distance minimum to the metric
projection property used in the geometric modules. -/
theorem squared_min_to_metric_projection
    {E : Type*} [NormedAddCommGroup E]
    (C : Set E) (a v : E) (hv : v ∈ C)
    (h : ∀ w ∈ C, ‖a-v‖^2 ≤ ‖a-w‖^2) :
    ‖a-v‖ = ⨅ w : C, ‖a-(w : E)‖ := by
  letI : Nonempty C := ⟨⟨v,hv⟩⟩
  apply le_antisymm
  · apply le_ciInf
    intro w
    have hw := h w w.property
    by_contra! hn
    have hp : 0 < (‖a-v‖-‖a-(w:E)‖)*(‖a-v‖+‖a-(w:E)‖) :=
      mul_pos (sub_pos.mpr hn) (by linarith [norm_nonneg (a-(w:E))])
    nlinarith only [hp, hw]
  · have hbounded : BddBelow (Set.range (fun w : C => ‖a-(w : E)‖)) := by
      refine ⟨(0 : ℝ), ?_⟩
      rintro y ⟨w, rfl⟩
      exact norm_nonneg _
    exact ciInf_le hbounded (⟨v,hv⟩ : C)

/-- The actual row-weighted matrix as a linear map on the Euclidean
coordinate space. -/
noncomputable def balanceLinearMap {M d : ℕ} (a : Fin M → Fin d → ℝ)
    (theta : Fin M → ℝ) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin M → ℝ) where
  toFun x j := theta j * (∑ l : Fin d, a j l * x l)
  map_add' x y := by
    ext j
    change theta j * (∑ l : Fin d, a j l * (x l+y l)) =
      theta j * (∑ l : Fin d, a j l * x l) +
        theta j * (∑ l : Fin d, a j l * y l)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    change theta j * (∑ l : Fin d, a j l * ((c • x) l)) =
      (RingHom.id ℝ c) • (theta j * (∑ l : Fin d, a j l * x l))
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    calc
      theta j * (∑ l : Fin d, a j l * (c*x l)) =
          theta j * (∑ l : Fin d, c * (a j l * x l)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = theta j * (c * (∑ l : Fin d, a j l * x l)) := by
        congr 1
        rw [Finset.mul_sum]
      _ = c * (theta j * (∑ l : Fin d, a j l * x l)) := by ring

/-- The coordinate constraints coincide with the intersection of the
Euclidean ball and the moment sublevel for the actual weighted rows. -/
theorem balance_slot_membership {M d : ℕ}
    (a : Fin M → Fin d → ℝ) (theta : Fin M → ℝ) (Q L R : ℝ)
    (hL : 0 ≤ L) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ momentSublevel (balanceLinearMap a theta) Q ((L*R)^Q) ∩
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) L ↔
    (∑ l : Fin d, (x l)^2) ≤ L^2 ∧
      (∑ j : Fin M, |theta j * (∑ l : Fin d, a j l*x l)|^Q) ≤ (L*R)^Q := by
  rw [EuclideanSpace.closedBall_zero_eq L hL]
  change ((∑ j : Fin M, |theta j * (∑ l : Fin d, a j l*x l)|^Q) ≤
      (L*R)^Q ∧ (∑ l : Fin d, (x l)^2) ≤ L^2) ↔ _
  exact and_comm

#print axioms balanceDistance_euclidean
#print axioms squared_min_to_metric_projection
#print axioms balance_slot_membership

end PTInterlace

