module
public import APSS_Nets
public import APSS_ConnectedMassEquivalence
public import Mathlib.Analysis.Normed.Lp.PiLp
public section
open scoped BigOperators ENNReal
namespace APSS
set_option maxHeartbeats 1000000

/-- The capped power ball is the unit ball of a maximum of two norms. -/
@[expose] def cappedPowerBall {ι : Type*} [Fintype ι] (p c : ℝ) (x : ι → ℝ) : Prop :=
  (∑ i, |x i|^p ≤ 1) ∧ ∀ i, |x i|^p ≤ c

/-- The actual finite half-net of the capped power ball, size at most 5^d.
The normed space is realized as a graph subspace of the product of the
finite Lp space and the max-norm space. -/
theorem exists_cappedPowerBall_halfNet {ι : Type*} [Fintype ι] {p c : ℝ}
    (hp : 1 ≤ p) (hc : 0 < c) :
    ∃ N : Finset (ι → ℝ), N.card ≤ 5^(Fintype.card ι) ∧
      (∀ x ∈ N, cappedPowerBall p c x) ∧
      ∀ x, cappedPowerBall p c x →
        ∃ y ∈ N, cappedPowerBall p c (fun i => 2*(x i-y i)) := by
  classical
  have hp0 : 0 < p := by linarith
  let e := ENNReal.ofReal p
  letI : Fact (1 ≤ e) := ⟨by exact_mod_cast ENNReal.ofReal_le_ofReal hp⟩
  let k := c^(1/p)
  have hk : 0 < k := Real.rpow_pos_of_pos hc _
  have hkP : k^p = c := by
    dsimp [k]; rw [← Real.rpow_mul hc.le,one_div_mul_cancel hp0.ne',Real.rpow_one]
  let f : (ι → ℝ) →ₗ[ℝ] (PiLp e (fun _ : ι => ℝ)) × (ι → ℝ) :=
    ((WithLp.linearEquiv e ℝ (ι → ℝ)).symm.toLinearMap).prod (k⁻¹ • LinearMap.id)
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg Prod.fst h
    exact (WithLp.linearEquiv e ℝ (ι → ℝ)).symm.injective he
  let g := LinearEquiv.ofInjective f hf
  let E := LinearMap.range f
  have hf₁ (x : ι → ℝ) : (f x).1 = (WithLp.linearEquiv e ℝ (ι → ℝ)).symm x := rfl
  have hf₂ (x : ι → ℝ) (i : ι) : (f x).2 i = k⁻¹*x i := rfl
  have hnorm (x : ι → ℝ) : ‖g x‖ ≤ 1 ↔ cappedPowerBall p c x := by
    change ‖f x‖ ≤ 1 ↔ _
    rw [Prod.norm_def,max_le_iff,hf₁]
    have he : e.toReal = p := ENNReal.toReal_ofReal hp0.le
    have he' : 0 < e.toReal := he ▸ hp0
    rw [PiLp.norm_eq_sum he',he]
    simp only [WithLp.linearEquiv_symm_apply,Real.norm_eq_abs]
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    have hA : (∑ i, |x i|^p)^(1/p) ≤ 1 ↔ ∑ i, |x i|^p ≤ 1 := by
      constructor
      · intro h
        have H := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h hp0.le
        rwa [← Real.rpow_mul (by positivity),one_div_mul_cancel hp0.ne',Real.rpow_one,Real.one_rpow] at H
      · intro h
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1/p)
    have hB (i : ι) : ‖(f x).2 i‖ ≤ 1 ↔ |x i|^p ≤ c := by
      rw [hf₂,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hk)]
      have H : k⁻¹*|x i| ≤ 1 ↔ |x i| ≤ k := by
        rw [← div_eq_inv_mul,div_le_iff₀ hk,one_mul]
      rw [H,← hkP]
      exact ⟨fun h => Real.rpow_le_rpow (abs_nonneg _) h hp0.le,
        fun h => by
          by_contra! hh
          exact (not_lt_of_ge h) (Real.rpow_lt_rpow hk.le hh hp0)⟩
    simp_rw [hB]
    exact and_congr hA Iff.rfl
  haveI : FiniteDimensional ℝ E := (LinearEquiv.ofInjective f hf).finiteDimensional
  have hdim : Module.finrank ℝ E = Fintype.card ι := by
    rw [← g.finrank_eq,Module.finrank_pi]
  obtain ⟨N,hN,hball,hcover⟩ := exists_halfNet_unitBall (E := E)
  let K := N.image g.symm
  refine ⟨K,Finset.card_image_le.trans (hdim ▸ hN),?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    apply (hnorm _).1
    simpa using hball z hz
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := hcover (g x) ((hnorm x).2 hx)
    refine ⟨g.symm z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    apply (hnorm _).1
    have he : (fun i => 2*(x i-g.symm z i)) = (2:ℝ) • (x-g.symm z) := by rfl
    rw [he,map_smul,map_sub,LinearEquiv.apply_symm_apply,norm_smul,Real.norm_ofNat]
    linarith

#print axioms exists_cappedPowerBall_halfNet
end APSS
