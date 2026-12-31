import RosWeightedSectionDim
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

theorem section_probability_dimension (c : ℝ) (hc : 0<c) :
    ∃ a : ℝ, 0<a ∧ ∀ R : ℝ, 1≤R →
      a*R≤1 ∨ ∃ k : ℕ, a*R≤k ∧ (129:ℝ)^k*(4*Real.exp (-c*R))<1 := by
  let a := c/2000
  have ha : 0<a := by positivity
  refine ⟨a,ha,?_⟩
  intro R hR
  by_cases h : a*R≤1
  · exact Or.inl h
  · have ht : 1<a*R := lt_of_not_ge h
    let k := ⌊c*R/1000⌋₊
    have hR0 : 0≤c*R/1000 := by positivity
    have hk := Nat.floor_le hR0
    have hk' := Nat.lt_floor_add_one (c*R/1000)
    change (k:ℝ)≤c*R/1000 at hk
    change c*R/1000<(k:ℝ)+1 at hk'
    have hkl : a*R≤(k:ℝ) := by
      unfold a at ht ⊢
      linarith
    have hk1 : 1≤(k:ℝ) := by linarith
    have h129 : (129:ℝ)≤Real.exp 200 := by linarith [Real.add_one_le_exp 200]
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤129) h129 k
    rw [← Real.exp_nat_mul] at hp
    have hE := mul_le_mul_of_nonneg_right hp (by positivity : 0≤4*Real.exp (-c*R))
    have hArg : (k:ℝ)*200+(-c*R)≤ -800*(k:ℝ) := by linarith
    have hExp : Real.exp (-800*(k:ℝ)) < 1/4 := by
      rw [show -800*(k:ℝ)=-(800*(k:ℝ)) by ring,Real.exp_neg]
      have hh : (4:ℝ)<Real.exp (800*(k:ℝ)) := by linarith [Real.add_one_le_exp (800*(k:ℝ))]
      simpa only [one_div] using (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).2 hh
    refine Or.inr ⟨k,hkl,?_⟩
    calc
      _ ≤ Real.exp ((k:ℝ)*200)*(4*Real.exp (-c*R)) := hE
      _ = 4*Real.exp ((k:ℝ)*200+(-c*R)) := by rw [Real.exp_add]; ring
      _ ≤ 4*Real.exp (-800*(k:ℝ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) (by norm_num)
      _ < 1 := by linarith

theorem section_one (p : ℝ≥0∞) [Fact (1≤p)] (hp : 0<p.toReal)
    (n : ℕ) (hn : 0<n) (w : Fin n→ℝ) (hw : ∀ i, 0≤w i) (hw1 : ∀ i, w i≤1) :
    SectionFits p w 2 1 := by
  let i : Fin n := ⟨0,hn⟩
  let V : (Fin 1→ℝ) →ₗ[ℝ] (Fin n→ℝ) :=
    { toFun := fun u => Pi.single i (u 0)
      map_add' := by intro u v; funext j; by_cases hj : j=i <;> simp [Pi.single_apply,hj]
      map_smul' := by intro c u; funext j; by_cases hj : j=i <;> simp [Pi.single_apply,hj] }
  refine ⟨V,?_⟩
  intro u
  have hL : RosComplex.lp p (V u)=|u 0| := by
    apply (Real.rpow_left_inj (norm_nonneg _) (abs_nonneg _) hp.ne').mp
    change RosComplex.lp p (V u)^p.toReal=|u 0|^p.toReal
    rw [RosNorm.lp_pow hp,sum_eq_single i]
    · simp [V]
    · intro j _ hji
      simp [V,Pi.single_eq_of_ne hji,Real.zero_rpow hp.ne']
    · simp
  have hS : (∑ j, (w j*‖V u j‖)^2)=(w i*|u 0|)^2 := by
    rw [sum_eq_single i]
    · simp [V,Real.norm_eq_abs]
    · intro j _ hji
      simp [V,Pi.single_eq_of_ne hji]
    · simp
  have hU : Real.sqrt (∑ j : Fin 1, (u j)^2)=|u 0| := by
    simp [Fin.sum_univ_one,Real.sqrt_sq_eq_abs]
  have hX : X p w (V u)=|u 0| := by
    unfold X
    rw [hL,hS,Real.sqrt_sq (mul_nonneg (hw _) (abs_nonneg _)),max_eq_left]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw1 _)
  rw [hU,hX]
  exact ⟨le_rfl,by linarith [abs_nonneg (u 0)]⟩

#print axioms section_probability_dimension
#print axioms section_one
end
end RosWeighted
