import LPChunks.IterationUniform
import LPChunks.LewisRows

namespace PTIterationScale
open Finset PTLewis
open scoped Classical
noncomputable section
universe u v z
set_option maxHeartbeats 2000000

theorem finite_real_of_proposition_2_1 (p sigma : ℝ) (hp : 2 < p) (hs : 0 < sigma)
    (red :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (I : Type v) [Fintype I] (V : Type z) [AddCommGroup V] [Module ℝ V]
        [FiniteDimensional ℝ V] (C : Type u) [Fintype C]
        (a : I → V →ₗ[ℝ] ℝ) (cost : C → I → ℝ),
        0 < rowRank a → 0 < Fintype.card I →
        128*(Fintype.card C : ℝ) ≤ (Fintype.card I : ℝ) →
        1 ≤ (Fintype.card I : ℝ)/(8*(rowRank a : ℝ)^(p/2)) →
        ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧
          32*(univ.filter (fun i => q i ≠ 0)).card ≤ 27*Fintype.card I ∧
          (∀ j, (∑ i, q i*cost j i) = ∑ i, cost j i) ∧
          ∀ x : V, |∑ i, (q i-1)*|a i x|^p| ≤
            K*((Fintype.card I : ℝ)/(8*(rowRank a : ℝ)^(p/2)))^(-(1/(2+sigma)))*
              (∑ i, |a i x|^p)) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (I : Type v) [Fintype I] (V : Type z) [AddCommGroup V] [Module ℝ V]
        [FiniteDimensional ℝ V] (C : Type u) [Fintype C]
        (a : I → V →ₗ[ℝ] ℝ) (c : C → I → ℝ)
        (n T : ℕ) (eta : ℝ), 0 < n → Module.finrank ℝ V ≤ n →
        0 < eta → eta ≤ 1 → 128*Fintype.card C ≤ T →
        B*(8*(n : ℝ)^(p/2))/eta^(2+sigma) ≤ T →
        ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (uniformSupport w).card ≤ T ∧
          (∀ x, (1-eta)*(∑ i, |a i x|^p) ≤ (∑ i, w i*|a i x|^p) ∧
            (∑ i, w i*|a i x|^p) ≤ (1+eta)*(∑ i, |a i x|^p)) ∧
          (∀ j, (∑ i, w i*c j i) = ∑ i, c j i) := by
  obtain ⟨K,hK,H⟩ := red
  let g := 1/(2+sigma)
  have hg : 0 < g := by unfold g; positivity
  obtain ⟨B,hB,hconst⟩ := iteration_uniform_constant K g hK hg
  refine ⟨B,hB,?_⟩
  intro I _ V _ _ _ C _ a c n T eta hn hdim he he1 hc ht
  have hp0 : 0 < p := by linarith
  let D := 8*(n : ℝ)^(p/2)
  have hd : 0 < D := by unfold D; positivity
  have hdt : D ≤ T := by
    have ha := Real.rpow_le_one he.le he1 (show 0 ≤ 2+sigma by linarith)
    have hb : D ≤ B*D := le_mul_of_one_le_left hd.le hB
    exact hb.trans ((le_div_iff₀ (show 0 < eta^(2+sigma) by positivity)).mpr
      (mul_le_of_le_one_right (by positivity) ha) |>.trans ht)
  have hcut : B*D/eta^(1/g) ≤ T := by simpa [g,D] using ht
  apply uniform_positive_iteration (fun x i => |a i x|^p) c
    (fun _ _ => by positivity) K g hK hg B hB hconst D eta T hd he he1 hcut hc
  intro w hw S hS hnon
  let b : S → V →ₗ[ℝ] ℝ := fun i => (w i)^(1/p) • a i
  have hb (i : S) (x : V) : |b i x|^p = w i*|a i x|^p := by
    exact iteration_absorb_root p (w i) (a i x) hp0 (hw i)
  have hr : 0 < rowRank b := by
    by_contra! h
    obtain ⟨x,i,hi⟩ := hnon
    apply hi
    rw [← hb i x,row_rank_zero b (Nat.eq_zero_of_le_zero h) i]
    simp [Real.zero_rpow hp0.ne']
  let d := 8*(rowRank b : ℝ)^(p/2)
  have hpos : 0 < d := by unfold d; positivity
  have hle : d ≤ D := by
    have h : (rowRank b : ℝ) ≤ n := by exact_mod_cast (row_rank_le b).trans hdim
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h (by positivity)) (by norm_num)
  have hT : (T : ℝ) < S.card := by exact_mod_cast hS
  have hN : 0 < (S.card : ℝ) := hd.trans_le (hdt.trans hT.le)
  have hsize : 1 ≤ (S.card : ℝ)/d := (one_le_div hpos).mpr (hle.trans (hdt.trans hT.le))
  have hcard : Fintype.card S = S.card := Fintype.card_coe S
  obtain ⟨q,hq,hsh,hcost,herr⟩ := H S V C b (fun j i => w i*c j i) hr
    (by rw [hcard]; omega) (by rw [hcard]; exact_mod_cast hc.trans hS.le)
    (by rw [hcard]; exact hsize)
  rw [hcard] at hsh
  refine ⟨q,hq,hsh,hcost,?_⟩
  intro x
  have hx := herr x
  simp only [hb,hcard] at hx
  refine hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK)
    (sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)))
  have hl := div_le_div_of_nonneg_left hN.le hpos hle
  exact Real.rpow_le_rpow_of_nonpos (div_pos hN hd) hl (neg_nonpos.mpr hg.le)

#print axioms finite_real_of_proposition_2_1

theorem finite_real_support_bound (p sigma : ℝ) (hp : 2 < p) (hs : 0 < sigma)
    (red :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (I : Type v) [Fintype I] (V : Type z) [AddCommGroup V] [Module ℝ V]
        [FiniteDimensional ℝ V] (C : Type u) [Fintype C]
        (a : I → V →ₗ[ℝ] ℝ) (cost : C → I → ℝ),
        0 < rowRank a → 0 < Fintype.card I →
        128*(Fintype.card C : ℝ) ≤ (Fintype.card I : ℝ) →
        1 ≤ (Fintype.card I : ℝ)/(8*(rowRank a : ℝ)^(p/2)) →
        ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧
          32*(univ.filter (fun i => q i ≠ 0)).card ≤ 27*Fintype.card I ∧
          (∀ j, (∑ i, q i*cost j i) = ∑ i, cost j i) ∧
          ∀ x : V, |∑ i, (q i-1)*|a i x|^p| ≤
            K*((Fintype.card I : ℝ)/(8*(rowRank a : ℝ)^(p/2)))^(-(1/(2+sigma)))*
              (∑ i, |a i x|^p)) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (I : Type v) [Fintype I] (V : Type z) [AddCommGroup V] [Module ℝ V]
        [FiniteDimensional ℝ V] (C : Type u) [Fintype C]
        (a : I → V →ₗ[ℝ] ℝ) (c : C → I → ℝ)
        (n : ℕ) (eta : ℝ), 0 < n → Module.finrank ℝ V ≤ n →
        0 < eta → eta ≤ 1 →
        ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ((uniformSupport w).card : ℝ) ≤
          max (128*(Fintype.card C : ℝ)) ((8*B+1)*((n : ℝ)^(p/2)/eta^(2+sigma))) ∧
          (∀ x, (1-eta)*(∑ i, |a i x|^p) ≤ (∑ i, w i*|a i x|^p) ∧
            (∑ i, w i*|a i x|^p) ≤ (1+eta)*(∑ i, |a i x|^p)) ∧
          (∀ j, (∑ i, w i*c j i) = ∑ i, c j i) := by
  obtain ⟨B,hB,H⟩ := finite_real_of_proposition_2_1 p sigma hp hs red
  refine ⟨B,hB,?_⟩
  intro I _ V _ _ _ C _ a c n eta hn hdim he he1
  let R := (n : ℝ)^(p/2)/eta^(2+sigma)
  have hr : 1 ≤ R := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (one_le_div (by positivity)).mpr
      ((Real.rpow_le_one he.le he1 (by linarith)).trans
        (Real.one_le_rpow h1 (by linarith)))
  let T := max (128*Fintype.card C) ⌈8*B*R⌉₊
  have hcut : B*(8*(n : ℝ)^(p/2))/eta^(2+sigma) ≤ T := by
    calc
      _ = 8*B*R := by unfold R; ring
      _ ≤ (⌈8*B*R⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ T := by exact_mod_cast (le_max_right (128*Fintype.card C) ⌈8*B*R⌉₊)
  obtain ⟨w,hw,ht,hx,hc⟩ := H I V C a c n T eta hn hdim he he1 (le_max_left _ _) hcut
  refine ⟨w,hw,?_,hx,hc⟩
  have hb : 0 ≤ B := by linarith
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 8*B*R from mul_nonneg (by positivity) (by linarith))
  apply (Nat.cast_le.mpr ht : ((uniformSupport w).card : ℝ) ≤ T).trans
  unfold T
  rw [Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
  exact max_le_max le_rfl (show (⌈8*B*R⌉₊ : ℝ) ≤ (8*B+1)*R by linarith)

#print axioms finite_real_support_bound
end
end PTIterationScale
