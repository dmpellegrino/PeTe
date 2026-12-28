import RosWeightedEndpointKhintchine
import RosWeightedEndpointNumeric
import RosWeightedEndpointFits
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] [InnerProductSpace ℝ K]

theorem endpoint_sign_power (p : ℝ) (hp : 2<p) (t m : ℕ) (ht : 2≤t)
    (hm : (t:ℝ)^(p/2+2)≤m) (ε : Fin (t*m)→Bool) :
    ((t:ℝ)*m)*(t:ℝ)^(p/2-1) ≤
      endpointXPower p ((m:ℝ)^(-(1/2-1/p))) (fun i=>if ε i then (1:K) else -1) := by
  have ht0 : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hm0 : 0<(m:ℝ) := (Real.rpow_pos_of_pos ht0 _).trans_le hm
  have hp0 : 0<p := by linarith
  unfold endpointXPower
  refine le_trans ?_ (le_max_right _ _)
  have hsum : (∑ i : Fin (t*m), ‖if ε i then (1:K) else -1‖^2) = (t:ℝ)*m := by
    simp only [apply_ite norm,norm_one,norm_neg,ite_self,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_mul]
  rw [hsum,← Real.rpow_mul hm0.le,show -(1/2-1/p)*p=1-p/2 by field_simp; ring,
    Real.mul_rpow ht0.le hm0.le]
  have he : (m:ℝ)^(1-p/2)*((t:ℝ)^(p/2)*(m:ℝ)^(p/2)) = (t:ℝ)^(p/2)*m := by
    rw [show (m:ℝ)^(1-p/2)*((t:ℝ)^(p/2)*(m:ℝ)^(p/2)) =
      (t:ℝ)^(p/2)*((m:ℝ)^(1-p/2)*(m:ℝ)^(p/2)) by ring,
      ← Real.rpow_add hm0,show 1-p/2+p/2=1 by ring,Real.rpow_one]
  rw [he]
  have htPow : (t:ℝ)*(t:ℝ)^(p/2-1)=(t:ℝ)^(p/2) := by
    calc
      _ = (t:ℝ)^(1:ℝ)*(t:ℝ)^(p/2-1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht0,show (1:ℝ)+(p/2-1)=p/2 by ring]
  rw [show (t:ℝ)*m*(t:ℝ)^(p/2-1)=((t:ℝ)*(t:ℝ)^(p/2-1))*m by ring,htPow]

theorem endpoint_sign_lower (p : ℝ) (hp : 2<p) (C : ℝ) (hC : 0<C)
    (hkh : ∀ (n : ℕ) (a : Fin n→K),
    (∑ ε : Fin n→Bool, ‖∑ i, if ε i then a i else -a i‖^p)
      ≤ (Fintype.card (Fin n→Bool):ℝ)*C*(∑ i, ‖a i‖^2)^(p/2))
    (t m N : ℕ) (ht : 2≤t) (hm : (t:ℝ)^(p/2+2)≤m)
    (T : (Fin (t*m)→K) →ₗ[K] (Fin N→K))
    (hT : ∀ x, endpointXPower p ((m:ℝ)^(-(1/2-1/p))) x ≤ endpointPower p (T x)) :
    ((t:ℝ)*m)*(t:ℝ)^(p/2-1) ≤ C*∑ j, (∑ i, ‖endpointRow T j i‖^2)^(p/2) := by
  classical
  let Ω := Fin (t*m)→Bool
  let x := fun (ε : Ω) i => if ε i then (1:K) else -1
  let n := (t:ℝ)*m
  let B := (t:ℝ)^(p/2-1)
  let M := (Fintype.card Ω:ℝ)
  have hM : 0<M := by unfold M; exact_mod_cast (Fintype.card_pos (α:=Ω))
  have hl (ε : Ω) : n*B ≤ endpointPower p (T (x ε)) :=
    (endpoint_sign_power (K:=K) p hp t m ht hm ε).trans (hT (x ε))
  have hr (ε : Ω) (j : Fin N) : T (x ε) j = ∑ i, if ε i then endpointRow T j i else -endpointRow T j i := by
    rw [endpoint_row_identity]
    apply sum_congr rfl
    intro i _
    unfold x
    split <;> simp
  have hs := sum_le_sum (s:=univ) (fun ε _=>hl ε)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  simp only [endpointPower,hr] at hs
  rw [sum_comm] at hs
  have hh := hs.trans (sum_le_sum (fun j _ => hkh (t*m) (endpointRow T j)))
  rw [← mul_sum,mul_assoc] at hh
  apply (mul_le_mul_left hM).mp
  simpa only [M,n,B,mul_assoc] using hh

/-- Quantitative near-endpoint obstruction with all constants depending only on p,
valid over real and complex scalars. -/
theorem endpoint_quantitative (p : ℝ) (hp : 2<p) :
    ∃ C : ℝ, 0<C ∧ ∀ (t m N : ℕ) (η : ℝ), 2≤t →
    (t:ℝ)^(p/2+2)≤m → 0≤η → η≤1 →
    2*C≤(t:ℝ)^(p/2-1) →
    ∀ T : (Fin (t*m)→K) →ₗ[K] (Fin N→K),
    (∀ x, endpointXPower p ((m:ℝ)^(-(1/2-1/p))) x ≤ endpointPower p (T x) ∧
      endpointPower p (T x) ≤ (2+η)*endpointXPower p ((m:ℝ)^(-(1/2-1/p))) x) →
    ((t:ℝ)*m)*((t:ℝ)^(p/2-1))^2 ≤
      max (16*C^2) (4*C)*(η+((t:ℝ)^(p/2-1))⁻¹)*N := by
  obtain ⟨k,hk,hkh⟩ := endpoint_khintchine (K:=K) p (by linarith)
  let C := k*endpointAggregateConstant p
  have hC : 0<C := mul_pos hk (endpointAggregateConstant_pos p)
  refine ⟨C,hC,?_⟩
  intro t m N η ht hm hη hη1 hlarge T hT
  have ht0 : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hm0 : 0<(m:ℝ) := (Real.rpow_pos_of_pos ht0 _).trans_le hm
  have hB : 0<(t:ℝ)^(p/2-1) := Real.rpow_pos_of_pos ht0 _
  apply endpoint_numeric_lower C ((t:ℝ)*m) _ _ N hC (mul_pos ht0 hm0) hB hlarge (by linarith) (Nat.cast_nonneg _)
  have hl := endpoint_sign_lower p hp k hk hkh t m N ht hm T (fun x=>(hT x).1)
  have hu := endpoint_aggregate p hp t m ht hm (by simp) η hη hη1 T hT
  dsimp only at hu
  simp only [Fintype.card_fin,Nat.cast_mul] at hu
  exact hl.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu hk.le)

#print axioms endpoint_quantitative
end
end RosWeighted
