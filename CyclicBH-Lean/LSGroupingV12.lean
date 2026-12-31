import PottsVarianceV11
import BernoulliConstantV12

namespace CyclicBH
open Finset

theorem uniformMean_twoValue (q : ℕ) [NeZero q] (g : ZMod q → ℝ)
    (a b : ℝ) (_hab : a ≠ b) (hg : ∀ z, g z = a ∨ g z = b) (F : ℝ → ℝ) :
    uniformMean q (fun z => F (g z)) =
      let r : ℝ := ((univ.filter fun z => g z = a).card : ℝ)/(q:ℝ)
      r*F a+(1-r)*F b := by
  classical
  let s : Finset (ZMod q) := univ.filter fun z => g z = a
  change uniformMean q (fun z => F (g z)) =
    ((s.card:ℝ)/(q:ℝ))*F a+(1-(s.card:ℝ)/(q:ℝ))*F b
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsum : ∑ z, F (g z) = (s.card:ℝ)*F a+(q-(s.card:ℝ))*F b := by
    rw [← sum_filter_add_sum_filter_not univ (fun z => g z = a)]
    have h1 : ∑ z ∈ (univ.filter fun z => g z = a), F (g z) = (s.card:ℝ)*F a := by
      rw [sum_congr rfl (fun z hz => by rw [(mem_filter.mp hz).2]), sum_const, nsmul_eq_mul]
    have h2 : ∑ z ∈ (univ.filter fun z => ¬g z = a), F (g z) = (q-(s.card:ℝ))*F b := by
      rw [sum_congr rfl (fun z hz => by rw [(hg z).resolve_left (mem_filter.mp hz).2]),
        sum_const, nsmul_eq_mul]
      congr 1
      have he : (univ.filter fun z : ZMod q => ¬g z = a) = sᶜ := by ext z; simp [s]
      rw [he, card_compl, ZMod.card, Nat.cast_sub (by simpa [ZMod.card] using card_le_univ s)]
    rw [h1,h2]
  unfold uniformMean
  rw [hsum]
  field_simp

theorem uniformVariance_twoValue (q : ℕ) [NeZero q] (g : ZMod q → ℝ)
    (a b : ℝ) (hab : a ≠ b) (hg : ∀ z, g z = a ∨ g z = b) :
    uniformVariance q g =
      let r : ℝ := ((univ.filter fun z => g z = a).card : ℝ)/(q:ℝ)
      r*(1-r)*(a-b)^2 := by
  classical
  have h1 := uniformMean_twoValue q g a b hab hg id
  have h2 := uniformMean_twoValue q g a b hab hg (fun t => t^2)
  dsimp at h1 h2 ⊢
  unfold uniformVariance
  rw [h1,h2]
  ring

theorem uniformEntropy_twoValue_raw (q : ℕ) [NeZero q] (g : ZMod q → ℝ)
    (a b : ℝ) (hab : a ≠ b) (hg : ∀ z, g z = a ∨ g z = b) :
    uniformMean q (fun z => (g z)^2*Real.log ((g z)^2)) -
      uniformMean q (fun z => (g z)^2)*Real.log (uniformMean q (fun z => (g z)^2)) =
      let r : ℝ := ((univ.filter fun z => g z = a).card : ℝ)/(q:ℝ)
      r*a^2*Real.log (a^2)+(1-r)*b^2*Real.log (b^2) -
        (r*a^2+(1-r)*b^2)*Real.log (r*a^2+(1-r)*b^2) := by
  classical
  have h1 := uniformMean_twoValue q g a b hab hg (fun t => t^2*Real.log (t^2))
  have h2 := uniformMean_twoValue q g a b hab hg (fun t => t^2)
  dsimp at h1 h2 ⊢
  rw [h1,h2]
  ring

theorem twoValue_weight_bounds (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (a b : ℝ)
    (hab : a ≠ b) (ha : ∃ z, g z = a) (hb : ∃ z, g z = b) :
    let r : ℝ := ((univ.filter fun z => g z = a).card : ℝ)/(q:ℝ)
    1/(q:ℝ) ≤ r ∧ r ≤ 1-1/(q:ℝ) := by
  classical
  let s : Finset (ZMod q) := univ.filter fun z => g z = a
  change 1/(q:ℝ) ≤ (s.card:ℝ)/(q:ℝ) ∧ (s.card:ℝ)/(q:ℝ) ≤ 1-1/(q:ℝ)
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : 1 ≤ s.card := by
    obtain ⟨z,hz⟩ := ha
    exact card_pos.mpr ⟨z,by simp [s,hz]⟩
  have h2 : s.card < q := by
    obtain ⟨z,hz⟩ := hb
    have hnot : z ∉ s := by simp [s,hz,hab.symm]
    have hss : s ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,by intro h; apply hnot; rw [h]; exact mem_univ z⟩
    have h := card_lt_card hss
    simpa [ZMod.card] using h
  constructor
  · apply (div_le_div_iff_of_pos_right hq).mpr
    exact_mod_cast h1
  · apply (div_le_iff₀ hq).mpr
    have hc : (s.card:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast h2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hq.ne']
    linarith

theorem uniformMean_const_value (q : ℕ) [NeZero q] (c : ℝ) :
    uniformMean q (fun _ => c) = c := by
  unfold uniformMean
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]

theorem uniformLSI_twoValue_from_bernoulli (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hBern : ∀ r a b : ℝ, 0 < r → r < 1 → 0 ≤ a → 0 ≤ b →
      r*a^2*Real.log (a^2)+(1-r)*b^2*Real.log (b^2) -
        (r*a^2+(1-r)*b^2)*Real.log (r*a^2+(1-r)*b^2) ≤
        bernoulliLSConstant r * r*(1-r)*(a-b)^2)
    (g : ZMod q → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ z, g z = a ∨ g z = b) :
    uniformMean q (fun z => (g z)^2*Real.log ((g z)^2)) -
      uniformMean q (fun z => (g z)^2)*Real.log (uniformMean q (fun z => (g z)^2)) ≤
      4*gammaPotts q * uniformVariance q g := by
  have hconst (c : ℝ) (hc : ∀ z, g z = c) :
      uniformMean q (fun z => (g z)^2*Real.log ((g z)^2)) -
      uniformMean q (fun z => (g z)^2)*Real.log (uniformMean q (fun z => (g z)^2)) ≤
      4*gammaPotts q * uniformVariance q g := by
    have he : g = fun _ => c := funext hc
    rw [he]
    unfold uniformVariance
    simp [uniformMean_const_value]
  by_cases hab : a = b
  · exact hconst b (fun z => (hg z).elim (fun h => h.trans hab) id)
  by_cases hA : ∃ z, g z = a
  · by_cases hB : ∃ z, g z = b
    · rw [uniformEntropy_twoValue_raw q g a b hab hg, uniformVariance_twoValue q g a b hab hg]
      let r : ℝ := ((univ.filter fun z => g z = a).card : ℝ)/(q:ℝ)
      change r*a^2*Real.log (a^2)+(1-r)*b^2*Real.log (b^2) -
        (r*a^2+(1-r)*b^2)*Real.log (r*a^2+(1-r)*b^2) ≤
        4*gammaPotts q * (r*(1-r)*(a-b)^2)
      have ⟨hr,hr1⟩ := twoValue_weight_bounds q g a b hab hA hB
      have hrpos : 0 < r := (by positivity : 0 < 1/(q:ℝ)).trans_le hr
      have hdiv : 0 < 1/(q:ℝ) := by positivity
      have hrlt : r < 1 := hr1.trans_lt (by linarith)
      have H := hBern r a b hrpos hrlt ha hb
      refine H.trans ?_
      have hh := bernoulliLSConstant_le_gamma_symm q hq r hr hr1
      calc
        _ = bernoulliLSConstant r * (r*(1-r)*(a-b)^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
    · exact hconst a (fun z => (hg z).resolve_right fun h => hB ⟨z,h⟩)
  · exact hconst b (fun z => (hg z).resolve_left fun h => hA ⟨z,h⟩)

end CyclicBH
