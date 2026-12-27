import RosCost
import RosRound
import RosPadding
namespace RosMiddle
open Finset
def Sections (p C : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ L : ℕ, (L:ℝ) ≤ C * (b:ℝ)^(p/2) ∧
    ∃ J : (Fin b → ℝ) →ₗ[ℝ] (Fin L → ℝ), ∀ v,
    (∑ k, v k ^ 2)^(p/2) ≤ ∑ i, |J v i|^p ∧
    (∑ i, |J v i|^p) ≤ C * (∑ k, v k ^ 2)^(p/2)

def Good (p w K : ℝ) (n N : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ), ∀ x,
    let U := max (∑ i, |x i|^p) (w^p * (∑ i, x i ^ 2)^(p/2))
    U ≤ a*(∑ i, |T x i|^p) ∧ a*(∑ i, |T x i|^p) ≤ K * U

lemma squeeze {X Y u v W B V : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hv : 0 ≤ v)
    (hw : 1 ≤ W) (huv : u ≤ W*v) (hvu : v ≤ W*u)
    (hb : 0 ≤ B) (hl : 1/2*(X+v*Y) ≤ V) (hh : V ≤ B*(X+v*Y)) :
    max X (u*Y) ≤ 2*W*V ∧ 2*W*V ≤ (4*W^2*B)*max X (u*Y) := by
  have hw0 : 0 ≤ W := by linarith
  have h := mul_le_mul_of_nonneg_left hl hw0
  have hwx := le_mul_of_one_le_left hx hw
  constructor
  · apply max_le
    · nlinarith [mul_nonneg hw0 (mul_nonneg hv hy)]
    · nlinarith [mul_le_mul_of_nonneg_right huv hy, mul_nonneg hw0 hx]
  · have hs : X+v*Y ≤ 2*W*max X (u*Y) := by
      nlinarith [mul_le_mul_of_nonneg_right hvu hy,
        mul_le_mul_of_nonneg_left (le_max_left X (u*Y)) hw0,
        mul_le_mul_of_nonneg_left (le_max_right X (u*Y)) hw0]
    have ht := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hs hb))
      (show 0 ≤ 2*W by positivity)
    convert ht using 1
    ring

noncomputable def K (p C : ℝ) := 4*((2:ℝ)^(p/2-1))^2*(C*RosPartition.upperConstant (p/2))

theorem middle {n : ℕ} {p w C : ℝ} (hp : 2 < p) (hc : 1 ≤ C) (hs : Sections p C)
    (hn : 0 < n) (hw : 0 ≤ w) (hl : (n:ℝ)^(-(1/2-1/p)) < w)
    (hu : w ≤ (n:ℝ)^(-(1/2-1/p)/2)) :
    ∃ N : ℕ, (N:ℝ) ≤ 4*C*2^(p-2)*(w^(2*p)*(n:ℝ)^(p-1)) ∧ Good p w (K p C) n N := by
  have ha : 0 < 1/2-1/p := by
    rw [sub_pos, div_lt_div_iff₀ (by linarith : 0 < p) (by norm_num : (0:ℝ)<2)]
    linarith
  obtain ⟨hb,hm,hnm,hmb,_,hb2,hw1,hw2⟩ := RosRound.rounding hn ha hl hu
  obtain ⟨L,hL,J,hJ⟩ := hs _ hb
  have hc0 : 0 ≤ C := by linarith
  obtain ⟨T,hT⟩ := RosPadding.real_blocks hp hm hb hnm hc0 J hJ
  have hdim := RosCost.cost hp hn hw hc hb hmb hb2 hL
  let b := ⌈(n:ℝ)*w^(1/(1/2-1/p))⌉₊
  let d := ⌈(b:ℝ)^(p/2-1)⌉₊
  have hb0 : 0 < b := hb
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  let W := (2:ℝ)^(p/2-1)
  have hW : 1 ≤ W := Real.one_le_rpow (by norm_num) (by linarith)
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  refine ⟨_,hdim,2*W*(1/(d:ℝ)),by positivity,T,?_⟩
  intro x
  obtain ⟨h1,h2⟩ := RosRound.weight_comparison hn hm hp hw hw1 hw2
  have hq : 1 < p/2 := by linarith
  have hD : 0 ≤ RosFamily.D (p/2) := RosGeo.factor_nonneg hq (RosUniform.pos _ hq).le
  have hB : 0 ≤ C*RosPartition.upperConstant (p/2) := by unfold RosPartition.upperConstant; positivity
  have hx : 0 ≤ ∑ i, |x i|^p := sum_nonneg fun i _ => by positivity
  have hy : 0 ≤ (∑ i, x i ^ 2)^(p/2) := Real.rpow_nonneg (sum_nonneg fun i _ => sq_nonneg _) _
  dsimp only
  rw [mul_assoc (2*W)]
  exact squeeze hx hy (by positivity) hW h1 h2 hB (hT x).1 (hT x).2
end RosMiddle
