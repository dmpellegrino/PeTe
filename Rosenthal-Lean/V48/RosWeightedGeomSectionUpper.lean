import RosWeightedFrameVariance
import RosWeightedEndpointQuantitative
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

/-- Every row of a map bounded by the Euclidean norm has square sum at most
the square of the bound. -/
theorem geom_row_sq_bound {k n : ℕ} (V : (Fin k→ℝ) →ₗ[ℝ] (Fin n→ℝ))
    (D : ℝ) (hD : 0≤D) (j : Fin n)
    (hV : ∀ u, |V u j| ≤ D*Real.sqrt (∑ i, (u i)^2)) :
    (∑ i, (endpointRow V j i)^2)≤D^2 := by
  let a := endpointRow V j
  let S := ∑ i, (a i)^2
  have hS : 0≤S := sum_nonneg fun i _=>sq_nonneg _
  have he : V a j=S := by
    rw [endpoint_row_identity]
    unfold S
    apply sum_congr rfl
    intro i _
    ring
  have h := hV a
  rw [he,abs_of_nonneg hS] at h
  change S≤D*Real.sqrt S at h
  have hs := Real.sq_sqrt hS
  have hs0 := Real.sqrt_nonneg S
  nlinarith [mul_nonneg hs0 (show 0≤D by exact hD)]

theorem geom_section_upper (p : ℝ≥0∞) [Fact (1≤p)] (hp : 2<p.toReal) :
    ∃ C : ℝ, 0<C ∧ ∀ (k n : ℕ) (w : Fin n→ℝ) (D : ℝ), 0≤D →
      ∀ V : (Fin k→ℝ) →ₗ[ℝ] (Fin n→ℝ),
      (∀ u, Real.sqrt (∑ i, (u i)^2) ≤ X p w (V u) ∧
        X p w (V u) ≤ D*Real.sqrt (∑ i, (u i)^2)) →
      (k:ℝ) ≤ C*D^2*((n:ℝ)^(2/p.toReal)+∑ i, (w i)^2) := by
  let r := p.toReal
  have hr : 2<r := hp
  have hr0 : 0<r := by linarith
  obtain ⟨c,hc,hkh⟩ := RosKh.real r hr0
  let C := c^(2/r)+1
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro k n w D hD V hV
  let a := endpointRow V
  let Ω := Fin k→Bool
  let M := (Fintype.card Ω:ℝ)
  have hM : 0<M := by unfold M; exact_mod_cast (Fintype.card_pos (α:=Ω))
  let x := fun ε : Ω => RosSigns.sign ε
  let P := fun ε : Ω => RosComplex.lp p (V (x ε))
  let Q := fun ε : Ω => ∑ j, (w j*V (x ε) j)^2
  have ha (j : Fin n) : (∑ i, (a j i)^2)≤D^2 := by
    apply geom_row_sq_bound V D hD j
    intro u
    calc
      _ = ‖V u j‖ := by rw [Real.norm_eq_abs]
      _ ≤ RosComplex.lp p (V u) := PiLp.norm_apply_le ((WithLp.equiv p (Fin n→ℝ)).symm (V u)) j
      _ ≤ X p w (V u) := le_max_left _ _
      _ ≤ _ := (hV u).2
  have hrow (ε : Ω) (j : Fin n) : V (x ε) j=RosKh.S (a j) ε := by
    rw [endpoint_row_identity]
    unfold x RosSigns.sign RosKh.S RosKh.term
    apply sum_congr rfl
    intro i _
    split <;> simp [a]
  have hP0 (ε : Ω) : 0≤P ε := norm_nonneg _
  have hPsum : (∑ ε, (P ε)^r) ≤ M*c*(n:ℝ)*(D^2)^(r/2) := by
    change (∑ ε : Ω, (RosComplex.lp p (V (x ε)))^p.toReal) ≤ _
    simp_rw [lp_pow_general p hr0,Real.norm_eq_abs,hrow]
    rw [sum_comm]
    calc
      _ ≤ ∑ j, M*c*(∑ i, (a j i)^2)^(r/2) := sum_le_sum fun j _=> hkh k (a j)
      _ ≤ ∑ _ : Fin n, M*c*(D^2)^(r/2) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sum_nonneg fun i _=>sq_nonneg _) (ha j) (by linarith)) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hQsum : (∑ ε, Q ε)≤M*D^2*(∑ j, (w j)^2) := by
    unfold Q
    simp_rw [mul_pow,hrow]
    rw [sum_comm]
    simp_rw [← mul_sum]
    have hv (j : Fin n) : (∑ ε, (RosKh.S (a j) ε)^2)=M*∑ i, (a j i)^2 := by
      have h := frame_sign_variance (a j)
      unfold finiteMean at h
      rw [div_eq_iff hM.ne'] at h
      simpa only [M,mul_comm] using h
    calc
      _ ≤ ∑ j, (w j)^2*(M*D^2) := by
        apply sum_le_sum
        intro j _
        change (w j)^2*(∑ ε : Ω, (RosKh.S (a j) ε)^2) ≤ _
        rw [hv]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha j) hM.le) (sq_nonneg _)
      _ = _ := by rw [← sum_mul]; ring
  have hl (ε : Ω) : (k:ℝ)≤(P ε)^2+Q ε := by
    have h := (hV (x ε)).1
    unfold x at h
    rw [RosSigns.sign_sq] at h
    have hQ0 : 0≤Q ε := sum_nonneg fun j _=>sq_nonneg _
    have hQeq : (∑ i, (w i*‖V (x ε) i‖)^2)=Q ε := by
      unfold Q
      simp only [Real.norm_eq_abs,mul_pow,sq_abs]
    unfold X at h
    change Real.sqrt (k:ℝ)≤max (P ε) (Real.sqrt (∑ i,(w i*‖V (x ε) i‖)^2)) at h
    rw [hQeq] at h
    rcases le_total (P ε) (Real.sqrt (Q ε)) with hle|hle
    · rw [max_eq_right hle] at h
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt (Nat.cast_nonneg k),Real.sq_sqrt hQ0] at hh
      linarith [sq_nonneg (P ε)]
    · rw [max_eq_left hle] at h
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt (Nat.cast_nonneg k)] at hh
      linarith
  have hmean := Real.arith_mean_le_rpow_mean univ (fun _ : Ω=>1/M)
    (fun ε=> (P ε)^2) (fun _ _=>by positivity)
    (by rw [sum_const,card_univ,nsmul_eq_mul]; exact mul_div_cancel₀ _ hM.ne')
    (fun ε _=>sq_nonneg _) (p:=r/2) (by linarith)
  have hpow (ε : Ω) : ((P ε)^2)^(r/2)=(P ε)^r := by
    rw [← Real.rpow_two,← Real.rpow_mul (hP0 ε),show (2:ℝ)*(r/2)=r by ring]
  simp only [hpow,← mul_sum,one_div_div] at hmean
  have hpr : (∑ ε, (P ε)^2)≤ M*c^(2/r)*(n:ℝ)^(2/r)*D^2 := by
    have happ : 1/M*(∑ ε, (P ε)^r)≤c*(n:ℝ)*(D^2)^(r/2) := by
      rw [one_div,inv_mul_le_iff₀ hM]
      simpa only [mul_assoc] using hPsum
    have hh := Real.rpow_le_rpow (mul_nonneg (by positivity) (sum_nonneg fun ε _=>Real.rpow_nonneg (hP0 ε) _)) happ (show 0≤2/r by positivity)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (sq_nonneg D) _),Real.mul_rpow hc.le (Nat.cast_nonneg _),
      ← Real.rpow_mul (sq_nonneg D),show r/2*(2/r)=1 by field_simp,Real.rpow_one] at hh
    have hh' := hmean.trans hh
    rw [one_div,inv_mul_le_iff₀ hM] at hh'
    simpa only [mul_assoc] using hh'
  have hs := sum_le_sum (s:=univ) (fun ε _=>hl ε)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib] at hs
  have hh := hs.trans (add_le_add hpr hQsum)
  have hbound : (k:ℝ)≤c^(2/r)*(n:ℝ)^(2/r)*D^2+D^2*(∑ j,(w j)^2) := by
    apply (mul_le_mul_left hM).mp
    change M*(k:ℝ)≤_
    rw [mul_add]
    simpa only [mul_assoc] using hh
  change (k:ℝ)≤C*D^2*((n:ℝ)^(2/r)+∑ i,(w i)^2)
  unfold C
  nlinarith only [hbound,mul_nonneg (sq_nonneg D) (Real.rpow_nonneg (Nat.cast_nonneg n) (2/r)),
    mul_nonneg (Real.rpow_nonneg hc.le (2/r)) (mul_nonneg (sq_nonneg D) (sum_nonneg (s:=univ) fun j _=>sq_nonneg (w j)))]

#print axioms geom_section_upper
end
end RosWeighted
