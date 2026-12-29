import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
open MeasureTheory Metric Set
open scoped BigOperators
namespace QuditNet
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem packing (s : Finset E) (hs : ∀ x ∈ s, ‖x‖ ≤ 1)
    (hp : (s : Set E).Pairwise (fun x y => 1/4 ≤ dist x y)) :
    s.card ≤ 9 ^ Module.finrank ℝ E := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  have hd : (s : Set E).PairwiseDisjoint (fun x => ball x (1/8)) := by
    intro x hx y hy ne
    exact ball_disjoint_ball (by linarith [hp hx hy ne])
  have hsub : (⋃ x ∈ s, ball x (1/8)) ⊆ ball (0:E) (9*(1/8)) := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp hz
    rw [mem_ball] at hz ⊢
    have he := dist_triangle z x 0
    rw [dist_zero_right x] at he
    linarith [hs x hx]
  have h := measureReal_mono (μ:=μ) hsub (measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at h
  simp_rw [Measure.addHaar_real_ball_center μ _ (1/8)] at h
  rw [Finset.sum_const,nsmul_eq_mul] at h
  have he : μ.real (ball (0:E) (9*(1/8))) =
      (9:ℝ)^Module.finrank ℝ E * μ.real (ball (0:E) (1/8)) := by
    rw [measureReal_def,Measure.addHaar_ball_mul_of_pos μ _ (by norm_num : (0:ℝ)<9),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [he] at h
  have hpos : 0 < μ.real (ball (0:E) (1/8)) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num : (0:ℝ)<1/8)).ne' measure_ball_lt_top.ne
  exact_mod_cast (le_of_mul_le_mul_right h hpos)


theorem net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ s : Finset E, s.card ≤ 9 ^ Module.finrank ℝ E ∧ (∀ x ∈ s, ‖x‖ ≤ 1) ∧
      ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ s, dist x y < 1/4 := by
  classical
  let P := fun n : ℕ => ∃ s : Finset E, s.card = n ∧ (∀ x ∈ s, ‖x‖ ≤ 1) ∧
    (s : Set E).Pairwise (fun x y => 1/4 ≤ dist x y)
  have h0 : P 0 := ⟨∅,rfl,by simp,by simp⟩
  obtain ⟨s,hs,hb,hd⟩ := Nat.findGreatest_spec (Nat.zero_le (9^Module.finrank ℝ E)) h0
  refine ⟨s,packing s hb hd,hb,?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ s := fun he => by have := h x he; rw [dist_self] at this; linarith
  have hu : ∀ z ∈ insert x s, ‖z‖ ≤ 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hm
    · exact hx
    · exact hb z hm
  have hp : (↑(insert x s) : Set E).Pairwise (fun a b => 1/4 ≤ dist a b) := by
    intro a ha b hb' ne
    rcases Finset.mem_insert.mp ha with rfl|hmem <;> rcases Finset.mem_insert.mp hb' with rfl|hb'
    · exact (ne rfl).elim
    · exact h _ hb'
    · rw [dist_comm]; exact h _ hmem
    · exact hd hmem hb' ne
  have hm : P (insert x s).card := ⟨_,rfl,hu,hp⟩
  have hh := Nat.le_findGreatest (packing _ hu hp) hm
  rw [← hs,Finset.card_insert_of_not_mem hn] at hh
  exact Nat.not_succ_le_self _ hh

theorem extend (s : Finset E) (cover : ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ s, dist x y < 1/4)
    (f : E → ℝ) (hf : Continuous f) (lin : ∀ x y, f ((4:ℝ) • (x-y)) = 4*(f x-f y))
    {C : ℝ} (hb : ∀ y ∈ s, |f y| ≤ C) (x : E) (hx : ‖x‖ ≤ 1) :
    |f x| ≤ (4/3)*C := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨u,hu,hm⟩ := (isCompact_closedBall (0:E) 1).exists_isMaxOn
    ⟨x,by simpa using hx⟩ hf.abs.continuousOn
  obtain ⟨y,hy,huy⟩ := cover u (by simpa using hu)
  have hr : (4:ℝ) • (u-y) ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4)]
    rw [dist_eq_norm] at huy
    linarith
  have h1 : |f ((4:ℝ) • (u-y))| ≤ |f u| := hm hr
  rw [lin,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at h1
  have h2 : |f x| ≤ |f u| := hm (by simpa using hx : x ∈ closedBall (0:E) 1)
  have h3 := abs_add_le (f u - f y) (f y)
  rw [sub_add_cancel] at h3
  linarith [hb y hy]

#print axioms net
#print axioms extend
end
end QuditNet
