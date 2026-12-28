import APSS_GridLattice

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- A list of k coordinate positions and mesh values describes a sparse vector. -/
def gridDecode (N d k : ℕ) (c : Fin k → Fin d × Fin (4*N+1)) (i : Fin d) : ℝ :=
  ∑ j, if (c j).1 = i then gridValue N (c j).2 else 0

/-- A finite family covering all k-sparse vectors encoded by k distinct positions. -/
def gridSparseFamily (N d k : ℕ) : Finset (Fin d → ℝ) := by
  classical
  exact Finset.univ.image (gridDecode N d k)

theorem gridSparseFamily_card (N d k : ℕ) :
    (gridSparseFamily N d k).card ≤ (d*(4*N+1))^k := by
  classical
  unfold gridSparseFamily
  exact Finset.card_image_le.trans (by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin])

theorem gridSparseFamily_mem_of_support {N d k : ℕ} (w : Fin d → ℝ)
    (hcard : (Finset.univ.filter fun i => w i ≠ 0).card = k)
    (hval : ∀ i, ∃ a : Fin (4*N+1), gridValue N a = w i) :
    w ∈ gridSparseFamily N d k := by
  classical
  let S := Finset.univ.filter fun i => w i ≠ 0
  let e : Fin k ≃ S := (Finset.equivFinOfCardEq hcard).symm
  choose a ha using hval
  let c : Fin k → Fin d × Fin (4*N+1) := fun j => ((e j).val,a (e j).val)
  unfold gridSparseFamily
  refine Finset.mem_image.mpr ⟨c,Finset.mem_univ _,?_⟩
  funext i
  unfold gridDecode
  by_cases hi : i ∈ S
  · let j := e.symm ⟨i,hi⟩
    have hj : (e j).val = i := by simp [j]
    rw [Finset.sum_eq_single j]
    · simp [c,hj,ha]
    · intro l _ hlj
      have hli : (e l).val ≠ i := by
        intro H
        apply hlj
        apply e.injective
        exact Subtype.ext (H.trans hj.symm)
      simp [c,hli]
    · simp
  · have hz : w i = 0 := by simpa [S] using hi
    rw [hz]
    apply Finset.sum_eq_zero
    intro j _
    have hj : (e j).val ≠ i := by
      intro H
      exact hi (H ▸ (e j).property)
    simp [c,hj]

theorem gridSparseFamily_mem_truncation {N d : ℕ} (hN : 0 < N) (w : Fin d → ℝ)
    (hw : ∀ i, gridLattice N (w i)) (hb : ∀ i, |w i| ≤ 1) {r : ℕ}
    (hr : r < d) (hδ : 0 < gridDelta w r) :
    gridTruncation w (r+1) ∈ gridSparseFamily N d (r+1) :=
  gridSparseFamily_mem_of_support _ (gridTruncation_support_card w hr hδ)
    (gridTruncation_value hN w hw hb (r+1))

/-- The actual positive-increment grid vectors form a finite family of the
advertised size. -/
theorem gridSparseFamily_card_truncations {N d k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (hkd : k ≤ d) (S : Finset (Fin d → ℝ))
    (hS : ∀ w ∈ S, ∃ u : Fin d → ℝ,
      (∀ i, gridLattice N (u i)) ∧ (∀ i, |u i| ≤ 1) ∧
      0 < gridDelta u (k-1) ∧ w = gridTruncation u k) :
    S.card ≤ (d*(4*N+1))^k := by
  have H : S ⊆ gridSparseFamily N d k := by
    intro w hw
    obtain ⟨u,hu,hb,hδ,rfl⟩ := hS w hw
    have he : k-1+1 = k := by omega
    simpa only [he] using gridSparseFamily_mem_truncation hN u hu hb
      (r := k-1) (by omega) hδ
  exact (Finset.card_le_card H).trans (gridSparseFamily_card N d k)

/-- The count including both matrices and all possible numbers of blocks. -/
theorem gridLevel_count {N d k : ℕ} (hN : 0 < N) (hd : d ≤ N) (hk : 0 < k) :
    2*N*(d*(4*N+1))^k ≤ (5*N)^(3*k) := by
  have ha : d*(4*N+1) ≤ (5*N)*(5*N) := by
    apply Nat.mul_le_mul <;> omega
  have hb : (2*N) ≤ (5*N)^k := by
    calc
      2*N ≤ 5*N := by omega
      _ ≤ (5*N)^k := by
        conv_lhs => rw [←pow_one (5*N)]
        exact Nat.pow_le_pow_right (by omega) hk
  calc
    _ ≤ (5*N)^k * ((5*N)*(5*N))^k :=
      Nat.mul_le_mul hb (Nat.pow_le_pow_left ha _)
    _ = (5*N)^(3*k) := by
      rw [show ((5*N)*(5*N))^k = (5*N)^(2*k) by rw [pow_mul,pow_two],←pow_add]
      congr 1
      omega

#print axioms gridSparseFamily_card
#print axioms gridSparseFamily_mem_of_support
#print axioms gridSparseFamily_mem_truncation
#print axioms gridSparseFamily_card_truncations
#print axioms gridLevel_count
end
end APSS
