import RosWeightedEndpointTailUpper
import RosWeightedCriticalThreshold
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

def endpointM (r : ℝ) (t : ℕ) : ℕ := ⌈(t:ℝ)^(r/2+2)⌉₊
def endpointN (r : ℝ) (t : ℕ) : ℕ := t*endpointM r t
def endpointW (r : ℝ) (t : ℕ) : Fin (endpointN r t) → ℝ :=
  fun _ => (endpointM r t : ℝ)^(-(1/2-1/r))

theorem endpoint_sequence_props (r : ℝ) (hr : 2<r) (t : ℕ) (ht : 2≤t) :
    (t:ℝ)^(r/2+2)≤endpointM r t ∧
    (endpointM r t : ℝ)≤2*(t:ℝ)^(r/2+2) ∧ t≤endpointN r t ∧
    (∀ i, 0≤endpointW r t i) ∧ (∀ i, endpointW r t i≤1) := by
  have ht1 : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have h1 := Real.one_le_rpow ht1 (show 0≤r/2+2 by linarith)
  have hm := Nat.le_ceil ((t:ℝ)^(r/2+2))
  have hm2 := Nat.ceil_lt_add_one (show 0≤(t:ℝ)^(r/2+2) by positivity)
  change (t:ℝ)^(r/2+2)≤endpointM r t at hm
  change (endpointM r t:ℝ)<(t:ℝ)^(r/2+2)+1 at hm2
  have hm1 : (1:ℝ)≤endpointM r t := h1.trans hm
  have hm1' : 1≤endpointM r t := by exact_mod_cast hm1
  have hW1 : -(1/2-1/r)≤0 := by
    apply neg_nonpos.mpr
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by linarith : 0<r)).mpr (by linarith)
  exact ⟨hm,by linarith,by unfold endpointN; exact Nat.le_mul_of_pos_right _ (by omega),
    fun i=>Real.rpow_nonneg (Nat.cast_nonneg _) _,fun i=>Real.rpow_le_one_of_one_le_of_nonpos hm1 hW1⟩

theorem endpoint_sequence_cost (r : ℝ) (hr : 2<r) (t : ℕ) (ht : 2≤t) :
    (∑ i, (endpointW r t i)^(2*r/(r-1)))^(r-1) =
      (endpointN r t:ℝ)*((t:ℝ)^(r/2-1))^2 := by
  obtain ⟨hm,_,_,_,_⟩ := endpoint_sequence_props r hr t ht
  have ht0 : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hm0 : 0<(endpointM r t:ℝ) := (Real.rpow_pos_of_pos ht0 _).trans_le hm
  have hr0 : 0<r := by linarith
  have hr1 : 0<r-1 := by linarith
  simp only [endpointW,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.rpow_nonneg hm0.le _) _),
    ← Real.rpow_mul (Real.rpow_nonneg hm0.le _),show 2*r/(r-1)*(r-1)=2*r by field_simp,
    ← Real.rpow_mul hm0.le,show -(1/2-1/r)*(2*r)=2-r by field_simp <;> ring]
  unfold endpointN
  rw [Nat.cast_mul,Real.mul_rpow ht0.le hm0.le]
  rw [mul_assoc,← Real.rpow_add hm0,show r-1+(2-r)=1 by ring,Real.rpow_one]
  have he : (t:ℝ)^((r/2-1)*2)=(t:ℝ)^(r-2) := by congr 1; ring
  rw [← Real.rpow_two ((t:ℝ)^(r/2-1)),← Real.rpow_mul ht0.le,he]
  calc
    _ = (t:ℝ)*((t:ℝ)^(r-2))*(endpointM r t:ℝ) := by
      rw [show (t:ℝ)*(t:ℝ)^(r-2)=(t:ℝ)^(r-1) by
        calc
          _=(t:ℝ)^(1:ℝ)*(t:ℝ)^(r-2) := by rw [Real.rpow_one]
          _=_ := by rw [← Real.rpow_add ht0,show 1+(r-2)=r-1 by ring]]
    _ = _ := by ring

#print axioms endpoint_sequence_props
#print axioms endpoint_sequence_cost
end
end RosWeighted
