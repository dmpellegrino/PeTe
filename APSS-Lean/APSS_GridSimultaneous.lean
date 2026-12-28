import APSS_GridNormalizedRatio
import Mathlib.Data.Finset.Sum

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

abbrev GridData (d : ℕ) := ℝ × (Fin d → ℝ) × (Fin d → ℝ)
abbrev GridTest (N m n : ℕ) := (Fin N × GridData n) ⊕ (Fin N × GridData m)

def gridDirectionTests (N d r : ℕ) : Finset (Fin N × GridData d) := by
  classical
  exact if r < d then Finset.univ ×ˢ gridIncrementFamily N d r else ∅

theorem gridDirectionTests_card {N d r : ℕ} (hN : 0 < N) (hd : d ≤ N) :
    (gridDirectionTests N d r).card ≤ N*(N*(4*N+1))^(r+1) := by
  classical
  unfold gridDirectionTests
  split
  · rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    apply Nat.mul_le_mul_left
    exact (gridIncrementFamily_card hN (by assumption)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hd) _)
  · simp

def gridAllTests (N m n r : ℕ) : Finset (GridTest N m n) :=
  (gridDirectionTests N n r).disjSum (gridDirectionTests N m r)

theorem gridAllTests_card {N m n r : ℕ} (hN : 0 < N) (hm : m ≤ N) (hn : n ≤ N) :
    (gridAllTests N m n r).card ≤ (5*N)^(3*(r+1)) := by
  rw [gridAllTests,Finset.card_disjSum]
  calc
    _ ≤ N*(N*(4*N+1))^(r+1) + N*(N*(4*N+1))^(r+1) :=
      Nat.add_le_add (gridDirectionTests_card hN hn) (gridDirectionTests_card hN hm)
    _ = 2*N*(N*(4*N+1))^(r+1) := by ring
    _ ≤ _ := gridLevel_count hN le_rfl (by omega)

theorem gridAllTests_card_exp {N m n r : ℕ} (hN : 0 < N) (hm : m ≤ N) (hn : n ≤ N)
    {L : ℝ} (hD : (5:ℝ)*(N:ℝ) ≤ Real.exp L) :
    ((gridAllTests N m n r).card:ℝ) ≤ Real.exp (3*((r:ℝ)+1)*L) := by
  have H : ((gridAllTests N m n r).card:ℝ) ≤ (5*(N:ℝ))^(3*(r+1)) := by
    exact_mod_cast gridAllTests_card (r := r) hN hm hn
  refine H.trans ((pow_le_pow_left₀ (by positivity) hD _).trans ?_)
  rw [← Real.exp_nat_mul]
  push_cast
  apply le_of_eq
  congr 1

def gridAllRatios {d m n N : ℕ} (r : ℕ) (L K : ℝ) (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (et : Fin n × Fin m → Fin d) :
    GridTest N m n → GSpace d → ℝ
  | .inl (b,a) => gridForwardRatio (b.val+1) r L K A e a
  | .inr (b,a) => gridTransposeRatio (b.val+1) r L K A et a

theorem gridAllRatios_subgaussian {d m n N : ℕ} (r : ℕ)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (et : Fin n × Fin m → Fin d)
    (he : Function.Injective e) (het : Function.Injective et) {L K : ℝ}
    (hL : 1 ≤ L) (hK : 0 < K) (hm : (m:ℝ) ≤ Real.exp L) (hn : (n:ℝ) ≤ Real.exp L)
    (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) (a : GridTest N m n) (ha : a ∈ gridAllTests N m n r) :
    HasSubgaussianMGF (gridAllRatios r L K A e et a)
      ⟨gridVarianceConstant/(((r:ℝ)+1)*L),by unfold gridVarianceConstant; positivity⟩ (stdGaussianE d) := by
  classical
  rw [gridAllTests,Finset.mem_disjSum] at ha
  rcases ha with ⟨⟨b,x⟩,hx,rfl⟩ | ⟨⟨b,x⟩,hx,rfl⟩
  · by_cases hr : r < n
    · rw [gridDirectionTests,if_pos hr,Finset.mem_product] at hx
      have hx' : x ∈ gridIncrementFamily N n r := hx.2
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx'
      exact gridForwardRatio_subgaussian (Nat.succ_pos b.val) A w e he r hL hK hm (Finset.mem_filter.mp hw).2 hcol
    · simp [gridDirectionTests,hr] at hx
  · by_cases hr : r < m
    · rw [gridDirectionTests,if_pos hr,Finset.mem_product] at hx
      have hx' : x ∈ gridIncrementFamily N m r := hx.2
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx'
      exact gridTransposeRatio_subgaussian (Nat.succ_pos b.val) A w et het r hL hK hn (Finset.mem_filter.mp hw).2 hcol
    · simp [gridDirectionTests,hr] at hx

/-- A single integrable random variable bounds every normalized increment
from both matrices, at every positive level and every admissible block count. -/
theorem gridSimultaneousEnvelope {d m n N : ℕ} (hN : 0 < N) (hm : m ≤ N) (hn : n ≤ N)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (et : Fin n × Fin m → Fin d)
    (he : Function.Injective e) (het : Function.Injective et) {L K : ℝ}
    (hL : 1 ≤ L) (hK : 0 < K) (hD : (5:ℝ)*(N:ℝ) ≤ Real.exp L)
    (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    ∃ W : GSpace d → ℝ, Integrable W (stdGaussianE d) ∧ (∀ z, 0 ≤ W z) ∧
      (∫ z, W z ∂stdGaussianE d) ≤ gridVarianceConstant/2+7 ∧
      ∀ r : Fin N, ∀ a ∈ gridAllTests N m n r.val,
        ∀ z, |gridAllRatios r.val L K A e et a z| ≤ W z := by
  letI : IsProbabilityMeasure (stdGaussianE d) := stdGaussianE_isProbabilityMeasure
  have hm' : (m:ℝ) ≤ Real.exp L := by
    have H : (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast hm
    linarith
  have hn' : (n:ℝ) ≤ Real.exp L := by
    have H : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
    linarith
  exact gridCommonEnvelope (stdGaussianE d) (fun r : Fin N => gridAllTests N m n r.val)
    (fun r => gridAllRatios r.val L K A e et) hL (by unfold gridVarianceConstant; positivity)
    (fun r => gridAllTests_card_exp hN hm hn hD)
    (fun r a ha => gridAllRatios_subgaussian r.val A e et he het hL hK hm' hn' hcol a ha)

#print axioms gridDirectionTests_card
#print axioms gridAllTests_card
#print axioms gridAllTests_card_exp
#print axioms gridAllRatios_subgaussian
#print axioms gridSimultaneousEnvelope
end
end APSS
