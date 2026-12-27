import LPChunks.PairedGridMass
import LPChunks.RootedFiniteColoring

open scoped BigOperators

namespace PTPairedGrid
open Finset

set_option maxHeartbeats 200000

/-- One coloring serves every cell of the finite grid. The exact constraints
are the prescribed costs together with the coordinates outside the
common retained set. No new estimate of a realized test is assumed. -/
theorem pgm_common_grid_coloring {C : Type*} [Fintype C]
    {M n : ℕ} (l v : ℕ) (hn : 0 < n)
    (F : Fin l × Fin v → Fin M → Finset ((Fin M → ℝ) × (Fin n → ℕ)))
    (L : Fin l × Fin v → Fin n → ℝ)
    (S : Finset (Fin M)) (u : C → Fin M → ℝ)
    (hL : ∀ b j, -Real.log (pgm_gridDiscard n b) ≤ L b j)
    (hF : ∀ b i, ∑ r ∈ F b i, Real.exp (-pgm_profileCost (L b) r.2) ≤ 1)
    (hcost : (Fintype.card C:ℝ) ≤ (M:ℝ)/128)
    (hmask : ((univ \ S).card:ℝ) ≤ (M:ℝ)/128) :
    ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
      4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
      (∀ c, (∑ i, w i*u c i) = ∑ i, u c i) ∧
      (∀ i ∉ S, w i = 1) ∧
      ∀ b i r, r ∈ F b i → r.2 ≠ 0 →
        |∑ j, (w j-1)*r.1 j| ≤
          Real.sqrt (32*∑ j, (r.2 j:ℝ)*L b j)*Real.sqrt (∑ j, (r.1 j)^2) := by
  classical
  let R : Fin l × Fin v → Type := fun b => ↥(pgm_gridRecords (F b) Prod.snd)
  letI : ∀ b, Fintype (R b) := fun b => by
    dsimp [R]
    infer_instance
  let D : Type := ↥((univ : Finset (Fin M)) \ S)
  letI : Fintype D := by dsimp [D]; infer_instance
  let e := WithLp.equiv 2 (Fin M → ℝ)
  let a : ∀ b, R b → EuclideanSpace ℝ (Fin M) :=
    fun _ q => e.symm q.val.1
  let lam : ∀ b, R b → ℝ := fun b q => pgm_threshold (L b) q.val.2
  let u' : C ⊕ D → EuclideanSpace ℝ (Fin M) :=
    Sum.elim (fun c => e.symm (u c))
      (fun i => e.symm (fun j => if j = i.val then 1 else 0))
  have hb : (∑ b, ∑ q : R b, Real.exp (-(lam b q)^2/16)) ≤ (M:ℝ)/64 := by
    calc
      _ = ∑ b, ∑ r ∈ pgm_gridRecords (F b) Prod.snd,
          Real.exp (-(pgm_threshold (L b) r.2)^2/16) := by
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_coe_sort (pgm_gridRecords (F b) Prod.snd)
          (fun r => Real.exp (-(pgm_threshold (L b) r.2)^2/16))
      _ ≤ _ := by
        simpa only [Fintype.card_fin] using
          pgm_common_grid_threshold_mass l v hn F Prod.snd L hL hF
  have hc : (Fintype.card (C ⊕ D):ℝ) ≤ (M:ℝ)/64 := by
    rw [Fintype.card_sum,Nat.cast_add]
    have hD : Fintype.card D = ((univ : Finset (Fin M)) \ S).card := by
      dsimp [D]
      exact Fintype.card_coe _
    rw [hD]
    linarith only [hcost,hmask]
  obtain ⟨w,hw,hs,hu,hd⟩ :=
    PTHeight.rooted_indexed_coloring R M a u' lam
      (fun b q => Real.sqrt_nonneg _) hb hc
  refine ⟨w,hw,hs,?_,?_,?_⟩
  · intro c
    exact hu (Sum.inl c)
  · intro i hi
    let k : D := ⟨i,mem_sdiff.mpr ⟨mem_univ i,hi⟩⟩
    have h := hu (Sum.inr k)
    change (∑ j : Fin M, w j*(if j=i then 1 else 0)) =
      ∑ j : Fin M, (if j=i then 1 else 0) at h
    simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,if_true] using h
  · intro b i r hr hnz
    let q : R b := ⟨r,pgm_grid_record_mem (F b) Prod.snd i r hr hnz⟩
    have h := hd b q
    have ha (j : Fin M) : a b q j = r.1 j := rfl
    have hl : lam b q = pgm_threshold (L b) r.2 := rfl
    have hnrm : ‖a b q‖ = Real.sqrt (∑ j, (r.1 j)^2) := by
      rw [EuclideanSpace.norm_eq]
      simp only [ha,Real.norm_eq_abs,sq_abs]
    rw [hl,hnrm] at h
    simp only [ha] at h
    simpa only [pgm_threshold,pgm_profileCost,sub_mul,one_mul,sum_sub_distrib] using h

#print axioms pgm_common_grid_coloring

end PTPairedGrid

