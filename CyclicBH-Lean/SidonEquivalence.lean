import HomogeneousBohr

namespace CyclicBH
open Finset
open scoped ComplexConjugate

/-- Fourier coefficients of a single character. -/
theorem cyclicFourierCharacter (q : ℕ) [NeZero q] {n : ℕ}
    (a p : Fin n → ZMod q) :
    fourier (cyc q) (fun z => ∏ j, cyc q (a j) (z j)) p =
      if p = a then 1 else 0 := by
  classical
  unfold fourier
  by_cases h : p = a
  · subst p
    rw [if_pos rfl]
    have he (z : Fin n → ZMod q) :
        (∏ j, cyc q (a j) (z j)) * conj (∏ j, cyc q (a j) (z j)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [norm_prod, cyc_norm]
    simp_rw [he]
    simp
  · rw [if_neg h]
    have hz : ∑ z : Fin n → ZMod q,
        (∏ j, cyc q (a j) (z j)) * conj (∏ j, cyc q (p j) (z j)) = 0 := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (Ne.symm h)
      apply prodOrth (fun i => cyc q (a i)) (fun i => cyc q (p i))
      refine ⟨j, characterZero (fun x => cyc q (a j) x * conj (cyc q (p j) x)) ?_ ?_⟩
      · intro x y
        simp only [cyc_add, map_mul]
        ring
      · intro he
        apply (cyc_inj q).ne hj
        funext x
        have hx := congrFun he x
        change cyc q (a j) x * conj (cyc q (p j) x) = 1 at hx
        have h1 : cyc q (p j) x * conj (cyc q (p j) x) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, cyc_norm]; simp
        calc
          _ = cyc q (a j) x * (cyc q (p j) x * conj (cyc q (p j) x)) := by rw [h1, mul_one]
          _ = cyc q (p j) x * (cyc q (a j) x * conj (cyc q (p j) x)) := by ring
          _ = _ := by rw [hx, mul_one]
    rw [hz, zero_div]

def homogeneousSidonValues (q n d : ℕ) [NeZero q] : Set ℝ :=
  {s | ∃ f : (Fin n → ZMod q) → ℂ, f ≠ 0 ∧
      (∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card = d) ∧
      s = (∑ p, ‖fourier (cyc q) f p‖) / ‖f‖}

noncomputable def homogeneousSidonConstant (q n d : ℕ) [NeZero q] : ℝ :=
  sSup (homogeneousSidonValues q n d)

lemma one_mem_homogeneousSidonValues (q n d : ℕ) [NeZero q]
    (hn : (homogeneousFrequencyLayer q n d).Nonempty) :
    1 ∈ homogeneousSidonValues q n d := by
  obtain ⟨a,ha⟩ := hn
  let f : (Fin n → ZMod q) → ℂ := fun z => ∏ j, cyc q (a j) (z j)
  have hnorm (z) : ‖f z‖ = 1 := by simp [f, norm_prod, cyc_norm]
  have hfn : ‖f‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => (hnorm z).le)
    (by simpa only [hnorm] using norm_le_pi_norm f 0)
  refine ⟨f, norm_pos_iff.mp (by rw [hfn]; exact zero_lt_one), ?_, ?_⟩
  · intro p hp
    change fourier (cyc q) (fun z => ∏ j, cyc q (a j) (z j)) p ≠ 0 at hp
    rw [cyclicFourierCharacter] at hp
    have h : p = a := by by_contra h; simp [h] at hp
    subst p
    exact (mem_filter.mp ha).2
  · rw [hfn, div_one]
    have h (p : Fin n → ZMod q) : ‖fourier (cyc q) f p‖ = if p = a then 1 else 0 := by
      unfold f
      rw [cyclicFourierCharacter]
      split_ifs <;> simp
    simp_rw [h]
    simp

lemma homogeneousSidonValues_bdd (q n d : ℕ) [NeZero q] (hd : 0 < d) :
    BddAbove (homogeneousSidonValues q n d) := by
  refine ⟨optimalUniformBH q d *
    ((homogeneousFrequencyLayer q n d).card : ℝ) ^ (((d : ℝ)-1)/(2*d)), ?_⟩
  rintro s ⟨f,hf,hs,rfl⟩
  apply (div_le_iff₀ (norm_pos_iff.mpr hf)).2
  simpa only [mul_right_comm] using homogeneousL1Optimal_all q hd f hs

lemma homogeneousRadial_eq (q : ℕ) [NeZero q] {n d : ℕ}
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card = d) (r : ℝ) :
    (∑ p, ‖fourier (cyc q) f p‖ * r ^ (supp p).card) =
      (∑ p, ‖fourier (cyc q) f p‖) * r ^ d := by
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  by_cases h : fourier (cyc q) f p = 0
  · simp [h]
  · rw [hs p h]

theorem homogeneousBohr_iff_sidon (q n d : ℕ) [NeZero q] (hd : 0 < d)
    (hn : (homogeneousFrequencyLayer q n d).Nonempty) (r : ℝ) :
    homogeneousBohrAdmissible q n d r ↔
      0 ≤ r ∧ r ≤ 1 ∧ homogeneousSidonConstant q n d * r ^ d ≤ 1 := by
  have hb := homogeneousSidonValues_bdd q n d hd
  have h1 := one_mem_homogeneousSidonValues q n d hn
  constructor
  · rintro ⟨hr,hr1,ha⟩
    refine ⟨hr,hr1,?_⟩
    by_cases hz : r = 0
    · simp [hz, hd.ne']
    have hp : 0 < r ^ d := pow_pos (lt_of_le_of_ne hr (Ne.symm hz)) _
    apply (le_div_iff₀ hp).mp
    apply csSup_le ⟨1,h1⟩
    rintro s ⟨f,hf,hs,rfl⟩
    apply (le_div_iff₀ hp).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hf)).2
    rw [one_mul, ← homogeneousRadial_eq q f hs r]
    exact ha f hs
  · rintro ⟨hr,hr1,hsmall⟩
    refine ⟨hr,hr1,fun f hs => ?_⟩
    by_cases hf : f = 0
    · subst f; simp [fourier]
    have hv : (∑ p, ‖fourier (cyc q) f p‖) / ‖f‖ ∈
        homogeneousSidonValues q n d := ⟨f,hf,hs,rfl⟩
    have h := (div_le_iff₀ (norm_pos_iff.mpr hf)).1 (le_csSup hb hv)
    rw [homogeneousRadial_eq q f hs r]
    calc
      _ ≤ (homogeneousSidonConstant q n d * ‖f‖) * r ^ d :=
        mul_le_mul_of_nonneg_right h (pow_nonneg hr _)
      _ = (homogeneousSidonConstant q n d * r ^ d) * ‖f‖ := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hsmall (norm_nonneg f)

/-- Equation (6.3): the Bohr radius is the inverse d-th root of the
exact interaction layer's Sidon constant. -/
theorem homogeneousBohr_eq_sidon (q n d : ℕ) [NeZero q] (hd : 0 < d)
    (hn : (homogeneousFrequencyLayer q n d).Nonempty) :
    homogeneousBohrRadius q n d = homogeneousSidonConstant q n d ^ (-(d : ℝ)⁻¹) := by
  let S := homogeneousSidonConstant q n d
  let r := S ^ (-(d : ℝ)⁻¹)
  have hS : 1 ≤ S := le_csSup (homogeneousSidonValues_bdd q n d hd)
    (one_mem_homogeneousSidonValues q n d hn)
  have hSp : 0 < S := by linarith
  have hd' : 0 < (d : ℝ) := by positivity
  have hr : 0 ≤ r := Real.rpow_nonneg hSp.le _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS
    (neg_nonpos.mpr (inv_nonneg.mpr hd'.le))
  have hpow : r ^ d = S⁻¹ := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hSp.le]
    have h : -((d : ℝ)⁻¹) * (d : ℝ) = -1 := by field_simp
    rw [h, Real.rpow_neg_one]
  have hmem : homogeneousBohrAdmissible q n d r :=
    (homogeneousBohr_iff_sidon q n d hd hn r).2 ⟨hr,hr1,by
      change S * r^d ≤ 1
      rw [hpow, mul_inv_cancel₀ hSp.ne']⟩
  apply le_antisymm
  · apply csSup_le ⟨r,hmem⟩
    intro t ht
    obtain ⟨ht0, _, htS⟩ := (homogeneousBohr_iff_sidon q n d hd hn t).1 ht
    change S * t^d ≤ 1 at htS
    have h : t ^ d ≤ r ^ d := by
      rw [hpow, ← one_div]
      apply (le_div_iff₀ hSp).2
      simpa only [mul_comm] using htS
    apply (Real.rpow_le_rpow_iff ht0 hr hd').mp
    simpa only [Real.rpow_natCast] using h
  · exact le_csSup ⟨1,fun t ht => ht.2.1⟩ hmem

end CyclicBH

#print axioms CyclicBH.cyclicFourierCharacter
#print axioms CyclicBH.one_mem_homogeneousSidonValues
#print axioms CyclicBH.homogeneousSidonValues_bdd
#print axioms CyclicBH.homogeneousRadial_eq
#print axioms CyclicBH.homogeneousBohr_iff_sidon
#print axioms CyclicBH.homogeneousBohr_eq_sidon
