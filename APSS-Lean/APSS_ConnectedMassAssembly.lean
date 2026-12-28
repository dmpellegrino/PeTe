module
public import APSS_NearMassAssembly
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 1500000

@[expose] noncomputable def farContribution {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (lx : Fin n → ℕ) (ly : Fin m → ℕ) (H : ℕ) : ℝ :=
  ∑ j, ∑ i, if lx j+H < ly i then M i j*x j*y i else 0

theorem far_level_separation {R p v δ : ℝ} (hR : 1 < R) (_hp : 0 < p) (hv : 0 < v)
    {m n : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    {lx : Fin n → ℕ} {ly : Fin m → ℕ} {H : ℕ}
    (hlx : powerLevels R p x lx) (hly : powerLevels R v y ly) (hδ : R⁻¹^H ≤ δ)
    (j : Fin n) (i : Fin m) (hx : x j ≠ 0) (hfar : lx j+H < ly i) :
    |y i|^v ≤ δ*|x j|^p := by
  have hR0 : 0 < R := by linarith
  have hβ := powerLevels_upper hR hv hly i
  have hα := (hlx j hx).1.le
  have hbase : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  calc
    _ ≤ R⁻¹^(ly i) := hβ
    _ ≤ R⁻¹^(lx j+1+H) := pow_le_pow_of_le_one hbase ((inv_lt_one₀ hR0).mpr hR).le (by omega)
    _ = R⁻¹^H * R⁻¹^(lx j+1) := by rw [pow_add,mul_comm]
    _ ≤ R⁻¹^H * |x j|^p := mul_le_mul_of_nonneg_left hα (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg (abs_nonneg _) _)

theorem farContribution_bound {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    (hSupport : ∀ i j, B i j = 0 → M i j = 0)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (lx : Fin n → ℕ) (ly : Fin m → ℕ) (H : ℕ)
    {p v q t u R V : ℝ}
    (hp : 0 < p) (hv : 0 < v) (hu : 0 ≤ u) (hR : 1 < R)
    (hpv : 1 ≤ 1/p+1/v) (hqt : 2*q ≤ 4*t/v)
    (hx : ∑ j, |x j|^p ≤ 1) (hlx : powerLevels R p x lx) (hly : powerLevels R v y ly)
    (hsep : R⁻¹^H ≤ Real.exp (-4*t*u)) (hV : 0 ≤ V)
    (hM : ∀ i j, |M i j| ≤ V)
    (hcol : ∀ j, ((columnSupport B j).card : ℝ) ≤ Real.exp (2*q*u)) :
    |farContribution M x y lx ly H| ≤ V := by
  classical
  let α := fun j => |x j|^p
  let β := fun i => |y i|^v
  let P := fun j => (columnSupport B j).filter (fun i => β i ≤ Real.exp (-4*t*u)*α j)
  have hα (j : Fin n) : (α j)^(1/p) = |x j| := by
    dsimp [α]; rw [← Real.rpow_mul (abs_nonneg _),mul_one_div_cancel hp.ne',Real.rpow_one]
  have hβ (i : Fin m) : (β i)^(1/v) = |y i| := by
    dsimp [β]; rw [← Real.rpow_mul (abs_nonneg _),mul_one_div_cancel hv.ne',Real.rpow_one]
  have hB := far_column_mass B M α β hp hv hu hpv hqt
    (fun j => Real.rpow_nonneg (abs_nonneg _) _) (fun i => Real.rpow_nonneg (abs_nonneg _) _)
    hx hV hM hcol
  unfold farContribution
  calc
    _ ≤ ∑ j, |∑ i, if lx j+H < ly i then M i j*x j*y i else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ i, |if lx j+H < ly i then M i j*x j*y i else 0| :=
      Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ i ∈ P j, |M i j| *(α j)^(1/p)*(β i)^(1/v) := by
      apply Finset.sum_le_sum
      intro j _
      -- Write the right sum over univ with the support indicator.
      have hP : Finset.univ.filter (fun i => i ∈ P j) = P j := by ext; simp
      rw [← hP,Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases hc : lx j+H < ly i
      · rw [if_pos hc]
        by_cases hxx : x j = 0
        · simp only [hxx,mul_zero,zero_mul,abs_zero]
          split_ifs <;> positivity
        by_cases hb0 : B i j = 0
        · simp only [hSupport i j hb0,zero_mul,abs_zero]
          split_ifs <;> positivity
        have hi : i ∈ P j := Finset.mem_filter.mpr ⟨by simp [columnSupport,hb0],
          far_level_separation hR hp hv hlx hly hsep j i hxx hc⟩
        rw [if_pos hi,hα,hβ,abs_mul,abs_mul]
      · rw [if_neg hc,abs_zero]
        split_ifs <;> positivity
    _ ≤ V := hB

/-- Split the full bilinear form into the four disjoint level regions. -/
theorem massBilinear_split {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (lx : Fin n → ℕ) (ly : Fin m → ℕ) (H : ℕ) :
    massBilinear M x y =
      nearContribution M x y lx ly false H +
      nearContribution (fun j i => M i j) y x ly lx true H +
      farContribution M x y lx ly H +
      farContribution (fun j i => M i j) y x ly lx H := by
  classical
  unfold massBilinear nearContribution farContribution
  rw [Finset.sum_comm (f := fun i j => if inNearWindow true H (ly i) (lx j)
    then M i j*y i*x j else 0)]
  rw [Finset.sum_comm (f := fun i j => if ly i+H < lx j then M i j*y i*x j else 0)]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [inNearWindow,true_or] -- normalize booleans
  by_cases h1 : lx j ≤ ly i
  · by_cases h2 : ly i ≤ lx j+H
    · have h3 : ¬ ly i < lx j := by omega
      have h4 : ¬ lx j+H < ly i := by omega
      have h5 : ¬ ly i+H < lx j := by omega
      simp [h1,h2,h3,h4,h5]
    · have h3 : ¬ ly i < lx j := by omega
      have h4 : lx j+H < ly i := by omega
      have h5 : ¬ ly i+H < lx j := by omega
      simp [h2,h3,h4,h5]
  · have h3 : ly i < lx j := by omega
    have h4 : ¬ lx j+H < ly i := by omega
    by_cases h5 : lx j ≤ ly i+H
    · have h6 : ¬ ly i+H < lx j := by omega
      simp [h1,h3,h4,h5,h6,h3.le]
      ring
    · have h6 : ly i+H < lx j := by omega
      simp [h1,h3,h4,h5,h6]
      ring

theorem columnMassTests_entry_bound {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    {p v R V : ℝ} (hp : 0 < p) (hv : 0 < v) (hR : 1 ≤ R)
    (hTests : columnMassTests B M p v R V) (i : Fin m) (j : Fin n) :
    |M i j| ≤ V := by
  classical
  let S : Finset (Fin n) := {j}
  let x : Fin n → ℝ := fun k => if k = j then 1 else 0
  let y : Fin m → ℝ := fun k => if k = i then 1 else 0
  have hc : CutConnected (columnNeighbors B) S := by
    intro T hn ht
    have hT : T = S := by
      obtain ⟨k,hk⟩ := hn
      have hkj : k = j := by simpa [S] using ht.subset hk
      subst k
      exact Finset.Subset.antisymm ht.subset (Finset.singleton_subset_iff.mpr hk)
    exact (ht.ne hT).elim
  have hpx (k : Fin n) : |x k|^p = if k = j then 1 else 0 := by
    by_cases hk : k = j <;> simp [x,hk,Real.zero_rpow hp.ne']
  have hvy (k : Fin m) : |y k|^v = if k = i then 1 else 0 := by
    by_cases hk : k = i <;> simp [y,hk,Real.zero_rpow hv.ne']
  have hx : ∑ k, |x k|^p ≤ 1 := by simp [hpx]
  have hy : ∑ k, |y k|^v ≤ 1 := by simp [hvy]
  have hxc (k : Fin n) : |x k|^p ≤ R/(S.card:ℝ) := by
    simp only [hpx,S,Finset.card_singleton,Nat.cast_one,div_one]
    split_ifs <;> linarith
  have hyc (k : Fin m) : |y k|^v ≤ R/(S.card:ℝ) := by
    simp only [hvy,S,Finset.card_singleton,Nat.cast_one,div_one]
    split_ifs <;> linarith
  have H := hTests S (by simp [S]) hc x y (fun k hk => by simp [S] at hk; simp [x,hk]) hx hy hxc hyc
  have he : massBilinear M x y = M i j := by
    unfold massBilinear
    simp [x,y,mul_ite,Finset.sum_ite_eq']
  rwa [he] at H

/-- Complete connected mass bound in the bilinear formulation, with the
explicit H+2 constant in both near directions. -/
theorem connected_mass_bilinear {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    (hSupport : ∀ i j, B i j = 0 → M i j = 0)
    {p q t v u R V : ℝ} (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v)
    (hpq : p ≤ q) (_hqt2 : q < 2) (hvt : v ≤ t) (hu : 0 ≤ u) (hR : 1 < R)
    (H : ℕ) (hsep : R⁻¹^H ≤ Real.exp (-4*t*u))
    (hpv : 1 ≤ 1/p+1/v) (hfar₁ : 2*q ≤ 4*t/v) (hfar₂ : 2*t ≤ 4*t/p)
    (hV : 0 ≤ V)
    (hcol : ∀ j, ((columnSupport B j).card : ℝ) ≤ Real.exp (2*q*u))
    (hrow : ∀ i, ((rowSupport B i).card : ℝ) ≤ Real.exp (2*t*u))
    (htests₁ : columnMassTests B M p v R V)
    (htests₂ : columnMassTests (fun j i => B i j) (fun j i => M i j) v p R V)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hx : ∑ j, |x j|^p ≤ 1)
    (hy : ∑ i, |y i|^v ≤ 1) :
    |massBilinear M x y| ≤ (((H:ℝ)+2)^(1/t)+((H:ℝ)+2)^(1/q)+2)*V := by
  have hp := hpt.left_pos
  have hv := hqv.right_pos
  obtain ⟨lx,hlx⟩ := exists_powerLevels hR hp x hx
  obtain ⟨ly,hly⟩ := exists_powerLevels hR hv y hy
  have hM := columnMassTests_entry_bound B M hp hv hR.le htests₁
  have hN1 := nearContribution_bound B M hSupport lx ly false H x y hpt hv hvt hR hV hx hy hlx hly htests₁
  have hN2 := nearContribution_bound (fun j i => B i j) (fun j i => M i j)
    (fun j i => hSupport i j) ly lx true H y x hqv.symm hp hpq hR hV hy hx hly hlx htests₂
  have hF1 := farContribution_bound B M hSupport x y lx ly H hp hv hu hR hpv hfar₁
    hx hlx hly hsep hV hM hcol
  have hF2 := farContribution_bound (fun j i => B i j) (fun j i => M i j)
    (fun j i => hSupport i j) y x ly lx H hv hp hu hR (by linarith : 1 ≤ 1/v+1/p)
    hfar₂ hy hly hlx hsep hV (fun j i => hM i j) hrow
  rw [massBilinear_split M x y lx ly H]
  refine (abs_add_le _ _).trans ?_
  have he := abs_add_le (nearContribution M x y lx ly false H +
    nearContribution (fun j i => M i j) y x ly lx true H) (farContribution M x y lx ly H)
  have he' := abs_add_le (nearContribution M x y lx ly false H)
    (nearContribution (fun j i => M i j) y x ly lx true H)
  nlinarith

#print axioms far_level_separation
#print axioms farContribution_bound
#print axioms massBilinear_split
#print axioms columnMassTests_entry_bound
#print axioms connected_mass_bilinear
end APSS
