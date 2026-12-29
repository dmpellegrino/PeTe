import Qudit_B_Net
import Qudit_B_Signs
open QuditSigns QuditNet
noncomputable section
namespace QuditUniform
variable {n : ℕ}
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Signs (n : ℕ) := Fin n × Fin n × Fin n → Bool
def form (s : Signs n) (x y z : Vec n) : ℝ :=
  ∑ i, ∑ j, ∑ k, sign (s (i,j,k)) * (x i * y j * z k)
set_option maxHeartbeats 800000

theorem uniform (hn : 0 < n) :
    ∃ s : Signs n, ∀ x y z : Vec n, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
      |form s x y z| ≤ 16 * Real.sqrt n := by
  classical
  obtain ⟨S,hc,hb,cover⟩ := net (Vec n)
  rw [finrank_euclideanSpace,Fintype.card_fin] at hc
  have card : Fintype.card (↥S × ↥S × ↥S) ≤ 9^(3*n) := by
    simp only [Fintype.card_prod,Fintype.card_coe]
    rw [mul_comm 3 n,pow_mul, show S.card*(S.card*S.card) = S.card^3 by ring]
    exact Nat.pow_le_pow_left hc _
  have he (x : ↥S) : ∑ i, (x.val i)^2 ≤ 1 := by
    have hh := hb x.val x.property
    rw [EuclideanSpace.norm_eq] at hh
    simp only [Real.norm_eq_abs,sq_abs] at hh
    simpa using (Real.sqrt_le_iff.mp hh).2
  obtain ⟨s,hs⟩ := trilinear_signs hn card (fun p => p.1.val) (fun p => p.2.1.val)
    (fun p => p.2.2.val) (fun p => he p.1) (fun p => he p.2.1) (fun p => he p.2.2)
  have hl (x y z : Vec n) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
      |form s x y z| ≤ 6 * Real.sqrt n := (hs (⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩)).le
  refine ⟨s,?_⟩
  intro x y z hx hy hz
  apply le_trans (b := (4/3)*((4/3)*((4/3)*(6 * Real.sqrt n))))
  · apply QuditNet.extend S cover (fun u => form s u y z) _ _ _ x hx
    · unfold form; fun_prop
    · intro u v
      simp only [form,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
        ← Finset.sum_sub_distrib,Finset.mul_sum]
      repeat' (apply Finset.sum_congr rfl; intro i _)
      ring
    intro a ha
    apply QuditNet.extend S cover (fun u => form s a u z) _ _ _ y hy
    · unfold form; fun_prop
    · intro u v
      simp only [form,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
        ← Finset.sum_sub_distrib,Finset.mul_sum]
      repeat' (apply Finset.sum_congr rfl; intro i _)
      ring
    intro b hb'
    apply QuditNet.extend S cover (fun u => form s a b u) _ _ _ z hz
    · unfold form; fun_prop
    · intro u v
      simp only [form,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
        ← Finset.sum_sub_distrib,Finset.mul_sum]
      repeat' (apply Finset.sum_congr rfl; intro i _)
      ring
    exact fun c hc' => hl a b c ha hb' hc'
  · linarith [Real.sqrt_nonneg (n:ℝ)]
#print axioms uniform
end QuditUniform
