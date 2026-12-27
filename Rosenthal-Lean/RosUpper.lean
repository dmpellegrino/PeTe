import RosMiddle
import RosSum
import RosEuclid
open RosMiddle
namespace RosUpper
lemma mono {n N : ℕ} {p w H K : ℝ} (h : Good p w H n N) (hk : H ≤ K) :
    Good p w K n N := by
  obtain ⟨a,ha,T,hT⟩ := h
  refine ⟨a,ha,T,fun x => ⟨(hT x).1,(hT x).2.trans (mul_le_mul_of_nonneg_right hk ?_)⟩⟩
  exact le_trans (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (le_max_left _ _)

noncomputable def target (p w : ℝ) (n : ℕ) :=
  min ((n:ℝ)^(p/2)) (n + w^(2*p)*(n:ℝ)^(p-1))

theorem powered_sections {p : ℝ} (hp : 2 < p) (hs0 : ∃ C : ℝ, 1 ≤ C ∧ RosMiddle.Sections p C) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w →
      ∃ N : ℕ, (N:ℝ) ≤ H * target p w n ∧ Good p w H n N := by
  obtain ⟨C,hC,hs⟩ := hs0
  let H := max (1+C) (max (4*C*2^(p-2)) (K p C))
  have h1 : 1+C ≤ H := le_max_left _ _
  have h2 : 4*C*2^(p-2) ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : K p C ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  have hH : 1 ≤ H := by linarith
  refine ⟨H,hH,?_⟩
  intro n hn w hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have hC0 : 0 ≤ C := by linarith
  unfold target
  rcases le_or_gt ((n:ℝ)^(p/2)) (n + w^(2*p)*(n:ℝ)^(p-1)) with h|h
  · rw [min_eq_left h]
    obtain ⟨L,hL,J,hJ⟩ := hs n hn
    obtain ⟨T,hT⟩ := RosSum.direct_bounds p hC0 hw J hJ
    refine ⟨n+L, ?_, mono (H:=1+C) ⟨1,zero_lt_one,T,fun x => by simpa only [one_mul] using hT x⟩ h1⟩
    rw [Nat.cast_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right h1 (by positivity))
    rw [add_mul,one_mul]
    exact add_le_add (Real.self_le_rpow_of_one_le hn1 (by linarith)) hL
  rw [min_eq_right h.le]
  have hB : 0 ≤ w^(2*p)*(n:ℝ)^(p-1) := by positivity
  by_cases hl : w ≤ (n:ℝ)^(-(1/2-1/p))
  · refine ⟨n, (le_add_of_nonneg_right hB).trans (le_mul_of_one_le_left (by positivity) hH),
      mono (H:=1) ⟨1,zero_lt_one,LinearMap.id,?_⟩ hH⟩
    intro x
    simp only [LinearMap.id_apply, max_eq_left (RosRound.small hn hp hw hl x),one_mul,le_refl,and_self]
  have hu : w ≤ (n:ℝ)^(-(1/2-1/p)/2) := by
    by_contra! hnot
    linarith [RosScale.threshold hn0 hp hnot.le]
  obtain ⟨N,hN,hT⟩ := middle hp hC hs hn hw (lt_of_not_ge hl) hu
  exact ⟨N,hN.trans (mul_le_mul h2 (le_add_of_nonneg_left hn0.le) hB (by linarith)),mono hT h3⟩

theorem powered {p c : ℝ} (hp : 2 < p) (hc : 0 < c) (flm : RosEuclid.FLM p c) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w →
      ∃ N : ℕ, (N:ℝ) ≤ H * target p w n ∧ Good p w H n N :=
  powered_sections hp (RosEuclid.euclidean hp hc flm)
#print axioms powered
end RosUpper
