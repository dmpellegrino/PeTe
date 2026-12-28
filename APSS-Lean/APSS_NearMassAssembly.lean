module
public import APSS_ConnectedMassBlocks
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 1200000

/-- Nonzero coordinates are assigned to successive geometric levels. -/
@[expose] def powerLevels {ι : Type*} (R p : ℝ) (x : ι → ℝ) (l : ι → ℕ) : Prop :=
  ∀ j, x j ≠ 0 → R⁻¹^(l j+1) < |x j|^p ∧ |x j|^p ≤ R⁻¹^(l j)

theorem exists_powerLevels {ι : Type*} [Fintype ι] {R p : ℝ}
    (hR : 1 < R) (_hp : 0 < p) (x : ι → ℝ) (hx : ∑ j, |x j|^p ≤ 1) :
    ∃ l : ι → ℕ, powerLevels R p x l := by
  classical
  have H (j : ι) : ∃ l : ℕ, x j ≠ 0 →
      R⁻¹^(l+1) < |x j|^p ∧ |x j|^p ≤ R⁻¹^l := by
    by_cases h : x j = 0
    · exact ⟨0,fun hn => (hn h).elim⟩
    · have hpj : 0 < |x j|^p := Real.rpow_pos_of_pos (abs_pos.mpr h) p
      have h1 := (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (abs_nonneg (x k)) p)
        (Finset.mem_univ j)).trans hx
      obtain ⟨l,hl⟩ := exists_nat_pow_near_of_lt_one hpj h1
        (inv_pos.mpr (by linarith : 0 < R)) ((inv_lt_one₀ (by linarith : 0 < R)).mpr hR)
      exact ⟨l,fun _ => hl⟩
  choose l hl using H
  exact ⟨l,hl⟩

theorem powerLevels_upper {ι : Type*} {R p : ℝ} (hR : 1 < R) (hp : 0 < p)
    {x : ι → ℝ} {l : ι → ℕ} (hl : powerLevels R p x l) (j : ι) :
    |x j|^p ≤ R⁻¹^(l j) := by
  by_cases h : x j = 0
  · simp [h,Real.zero_rpow hp.ne']; positivity
  · exact (hl j h).2

theorem levelComponent_data {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (U : Finset (Fin n)) (lx : Fin n → ℕ) (L : Finset ℕ)
    (S : Σ _ : ℕ, Finset (Fin n)) (hS : S ∈ levelComponents B U lx L) :
    S.2.Nonempty ∧ CutConnected (columnNeighbors B) S.2 ∧
    ∀ j ∈ S.2, j ∈ U ∧ lx j = S.1 := by
  classical
  have hm := (Finset.mem_sigma.mp hS).2
  have hne := supportComponents_nonempty _ _ hm
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
  refine ⟨hne,?_,?_⟩
  · rw [← he]; exact component_cutConnected _ _ (columnNeighbors_symm B) a
  · intro j hj
    exact Finset.mem_filter.mp (component_subset _ _ a (he.symm ▸ hj))

/-- One-sided window, with an optional strict lower endpoint to avoid counting
the equal-level terms twice after transposition. -/
@[expose] def inNearWindow (strict : Bool) (H l d : ℕ) : Prop :=
  l ≤ d ∧ d ≤ l+H ∧ (strict = false ∨ l < d)

@[expose] noncomputable def windowRows {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (ly : Fin m → ℕ) (strict : Bool) (H : ℕ) (S : Σ _ : ℕ, Finset (Fin n)) :
    Finset (Fin m) :=
  (nearRows B ly H S).filter fun i => strict = false ∨ S.1 < ly i

@[expose] noncomputable def nearContribution {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ)
    (lx : Fin n → ℕ) (ly : Fin m → ℕ) (strict : Bool) (H : ℕ) : ℝ := by
  classical
  exact ∑ j, ∑ i, if inNearWindow strict H (lx j) (ly i) then M i j*x j*y i else 0

/-- Exact reindexing, without taking absolute values before the component sum. -/
theorem nearContribution_eq_components {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    (hSupport : ∀ i j, B i j = 0 → M i j = 0)
    (U : Finset (Fin n)) (lx : Fin n → ℕ) (L : Finset ℕ)
    (hL : ∀ j ∈ U, lx j ∈ L) (ly : Fin m → ℕ) (strict : Bool) (H : ℕ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hU : ∀ j ∉ U, x j = 0) :
    nearContribution M x y lx ly strict H =
      ∑ S ∈ levelComponents B U lx L, ∑ j ∈ S.2, ∑ i ∈ windowRows B ly strict H S,
        M i j*x j*y i := by
  classical
  unfold nearContribution
  let w (j : Fin n) := ∑ i, if inNearWindow strict H (lx j) (ly i)
    then M i j*x j*y i else 0
  change ∑ j, w j = _
  have hsum : (∑ j, w j) = ∑ j ∈ U, w j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ U)
    intro j _ hj
    simp [w,hU j hj]
  rw [hsum,← levelComponents_mass B U lx L hL w]
  apply Finset.sum_congr rfl
  intro S hS
  have hd := (levelComponent_data B U lx L S hS).2.2
  apply Finset.sum_congr rfl
  intro j hj
  have hl := (hd j hj).2
  unfold w windowRows nearRows
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [hl]
  by_cases hnear : inNearWindow strict H S.1 (ly i)
  · have H' := hnear
    unfold inNearWindow at H'
    by_cases hb : B i j = 0
    · simp [hSupport i j hb]
    · have ht : ∃ k ∈ S.2, B i k ≠ 0 := ⟨j,hj,hb⟩
      simp [hnear,H'.1,H'.2.1,H'.2.2,ht]
  · rw [if_neg hnear]
    unfold inNearWindow at hnear
    by_cases h : S.1 ≤ ly i ∧ ly i ≤ S.1+H
    · have h' : ¬ (strict = false ∨ S.1 < ly i) := fun hs => hnear ⟨h.1,h.2,hs⟩
      simp [h']
    · by_cases h1 : S.1 ≤ ly i
      · have h2 : ¬ ly i ≤ S.1+H := fun h2 => h ⟨h1,h2⟩
        simp [h2]
      · simp [h1]

/-- Both versions of the near-window contribution, including the reverse strict
window, satisfy the Hölder bound of the manuscript (with H+2 in both cases). -/
theorem nearContribution_bound {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    (hSupport : ∀ i j, B i j = 0 → M i j = 0)
    (lx : Fin n → ℕ) (ly : Fin m → ℕ) (strict : Bool) (H : ℕ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) {p t v R V : ℝ}
    (hpt : p.HolderConjugate t) (hv : 0 < v) (hvt : v ≤ t) (hR : 1 < R)
    (hV : 0 ≤ V) (hx : ∑ j, |x j|^p ≤ 1) (hy : ∑ i, |y i|^v ≤ 1)
    (hlx : powerLevels R p x lx) (hly : powerLevels R v y ly)
    (hTests : columnMassTests B M p v R V) :
    |nearContribution M x y lx ly strict H| ≤ ((H:ℝ)+2)^(1/t)*V := by
  classical
  let U := Finset.univ.filter fun j => x j ≠ 0
  let L := U.image lx
  let F := levelComponents B U lx L
  have hL (j : Fin n) (hj : j ∈ U) : lx j ∈ L := Finset.mem_image_of_mem lx hj
  have hU (j : Fin n) (hj : j ∉ U) : x j = 0 := by simpa [U] using hj
  have hp := hpt.left_pos
  have hR0 : 0 < R := by linarith
  let a (S : Σ _ : ℕ, Finset (Fin n)) := (∑ j ∈ S.2, |x j|^p)^(1/p)
  let d (S : Σ _ : ℕ, Finset (Fin n)) := (∑ i ∈ nearRows B ly H S, |y i|^v)^(1/v)
  rw [nearContribution_eq_components B M hSupport U lx L hL ly strict H x y hU]
  calc
    _ ≤ ∑ S ∈ F, |∑ j ∈ S.2, ∑ i ∈ windowRows B ly strict H S, M i j*x j*y i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ F, a S * max (d S) ((a S)^(p/v)) * V := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨hne,hconn,hdata⟩ := levelComponent_data B U lx L S hS
      let c := R⁻¹^(S.1)
      have hc : 0 < c := by dsimp [c]; positivity
      have hlo (j : Fin n) (hj : j ∈ S.2) : c/R ≤ |x j|^p := by
        have H := hdata j hj
        have hnon : x j ≠ 0 := (Finset.mem_filter.mp H.1).2
        have hh := (hlx j hnon).1.le
        rw [H.2,pow_succ,← div_eq_mul_inv] at hh
        exact hh
      have hhi (j : Fin n) (hj : j ∈ S.2) : |x j|^p ≤ c := by
        have hh := powerLevels_upper hR hp hlx j
        rwa [(hdata j hj).2] at hh
      have hyhi (i : Fin m) (hi : i ∈ windowRows B ly strict H S) : |y i|^v ≤ c := by
        have hi' := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1
        exact (powerLevels_upper hR hv hly i).trans
          (pow_le_pow_of_le_one (inv_nonneg.mpr hR0.le) ((inv_lt_one₀ hR0).mpr hR).le hi')
      exact normalized_connected_block B M S.2 _ _ (Finset.filter_subset _ _) x y hp hv hR0 hc
        hne hconn hlo hhi hyhi hTests
    _ = (∑ S ∈ F, a S * max (d S) ((a S)^(p/v)))*V := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (connected_near_mass_holder B U lx L hL ly H x y hpt hv hvt hx hy) hV

#print axioms exists_powerLevels
#print axioms powerLevels_upper
#print axioms levelComponent_data
#print axioms nearContribution_eq_components
#print axioms nearContribution_bound
end APSS
