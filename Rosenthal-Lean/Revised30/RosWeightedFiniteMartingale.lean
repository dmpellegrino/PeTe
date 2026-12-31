import RosWeightedTruncation
open Finset
namespace RosWeighted
noncomputable section
variable {Ω L : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype L] [DecidableEq L]

def fiberMean (label : Ω → L) (f : Ω → ℝ) (a : L) : ℝ :=
  (∑ x ∈ univ.filter (fun x => label x = a), f x) /
    ((univ.filter (fun x => label x = a)).card:ℝ)

theorem fiberMean_preserves (S : Finset Ω) (label : Ω → L) (f : Ω → ℝ)
    (hsat : ∀ x ∈ S, ∀ y, label y = label x → y ∈ S) :
    ∑ x ∈ S, fiberMean label f (label x) = ∑ x ∈ S, f x := by
  classical
  have hf (g : Ω → ℝ) : (∑ x ∈ S, g x) =
      ∑ a : L, ∑ x ∈ S.filter (fun x => label x = a), g x := by
    simpa using (sum_fiberwise_eq_sum_filter S (univ : Finset L) label g).symm
  rw [hf (fun x => fiberMean label f (label x)),hf f]
  apply sum_congr rfl
  intro a ha
  let T := S.filter (fun x => label x = a)
  have hh : (∑ x ∈ T, fiberMean label f (label x)) = (T.card:ℝ)*fiberMean label f a := by
    calc
      _ = ∑ x ∈ T, fiberMean label f a := sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
      _ = _ := by simp [nsmul_eq_mul]
  change (∑ x ∈ T, fiberMean label f (label x)) = ∑ x ∈ T, f x
  rw [hh]
  by_cases hT : T.Nonempty
  · obtain ⟨x,hx⟩ := hT
    have he : T = univ.filter (fun y => label y = a) := by
      ext y
      simp only [T,mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun h => ⟨hsat x (mem_filter.mp hx).1 y (h.trans (mem_filter.mp hx).2.symm),h⟩⟩
    have hcard : 0 < T.card := card_pos.mpr ⟨x,hx⟩
    have hc : (T.card:ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
    unfold fiberMean
    rw [← he]
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp hT]
    simp

theorem fiberMean_refinement (label next : Ω → L) (f : Ω → ℝ)
    (href : ∀ x y, next x = next y → label x = label y) (a : L) :
    ∑ x ∈ univ.filter (fun x => label x = a),
      (fiberMean next f (next x)-fiberMean label f (label x)) = 0 := by
  classical
  let S := univ.filter (fun x => label x = a)
  have h1 := fiberMean_preserves S next f (fun x hx y hy =>
    mem_filter.mpr ⟨mem_univ _,(href y x hy).trans (mem_filter.mp hx).2⟩)
  have h2 := fiberMean_preserves S label f (fun x hx y hy =>
    mem_filter.mpr ⟨mem_univ _,hy.trans (mem_filter.mp hx).2⟩)
  change ∑ x ∈ S, (fiberMean next f (next x)-fiberMean label f (label x)) = 0
  rw [sum_sub_distrib,h1,h2,sub_self]

theorem fiberMean_increment_bound (label next : Ω → L) (f : Ω → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (href : ∀ x y, next x = next y → label x = label y)
    (hdiam : ∀ x y, label x = label y →
      |fiberMean next f (next x)-fiberMean next f (next y)| ≤ b) (x : Ω) :
    |fiberMean next f (next x)-fiberMean label f (label x)| ≤ b := by
  classical
  let S := univ.filter (fun y => label y = label x)
  have hS : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast hS.card_pos
  have h1 := fiberMean_preserves S next f (fun z hz y hy =>
    mem_filter.mpr ⟨mem_univ _,(href y z hy).trans (mem_filter.mp hz).2⟩)
  have he : fiberMean label f (label x) = (∑ y ∈ S, fiberMean next f (next y))/(S.card:ℝ) := by
    rw [h1]
    rfl
  rw [he]
  have hEq : fiberMean next f (next x) - (∑ y ∈ S, fiberMean next f (next y))/(S.card:ℝ) =
      (∑ y ∈ S, (fiberMean next f (next x)-fiberMean next f (next y)))/(S.card:ℝ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp <;> ring
  rw [hEq,abs_div,abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ y ∈ S, |fiberMean next f (next x)-fiberMean next f (next y)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ S, b := sum_le_sum fun y hy => hdiam x y (mem_filter.mp hy).2.symm
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

/-- A finite Doob martingale bound expressed directly in terms of
successive conditional means. No probabilistic black-box assumptions. -/
theorem finite_exposure_azuma (N : ℕ) (label : ℕ → Ω → L) (f : Ω → ℝ) (b : ℕ → ℝ)
    (hfirst : ∀ x y, label 0 x = label 0 y)
    (hlast : ∀ x y, label N x = label N y → f x = f y)
    (href : ∀ n x y, label (n+1) x = label (n+1) y → label n x = label n y)
    (hb : ∀ n, 0 ≤ b n)
    (hdiam : ∀ n x y, label n x = label n y →
      |fiberMean (label (n+1)) f (label (n+1) x)-fiberMean (label (n+1)) f (label (n+1) y)| ≤ b n)
    (B r : ℝ) (hB : 0 < B) (hr : 0 < r)
    (hbudget : ∑ n ∈ range N, (b n)^2 ≤ B) :
    RosUnion.mass (univ.filter fun x => r ≤ |f x-(∑ y : Ω, f y)/(Fintype.card Ω:ℝ)|) ≤
      2*Real.exp (-r^2/(2*B)) := by
  classical
  let c := (∑ y : Ω, f y)/(Fintype.card Ω:ℝ)
  let past := fun n x => fiberMean (label n) f (label n x)-c
  let d := fun n x => fiberMean (label (n+1)) f (label (n+1) x)-fiberMean (label n) f (label n x)
  have h0 : ∀ x, past 0 x = 0 := by
    intro x
    have he : (univ.filter fun y : Ω => label 0 y = label 0 x) = univ := by ext y; simp [hfirst y x]
    simp [past,c,fiberMean,he]
  have hlast' : ∀ x, past N x = f x-c := by
    intro x
    let S := univ.filter (fun y => label N y = label N x)
    have hS : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have hc : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    have hh : (∑ y ∈ S, f y) = (S.card:ℝ)*f x := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro y hy
      exact hlast y x (mem_filter.mp hy).2
    change (∑ y ∈ S, f y)/(S.card:ℝ)-c = f x-c
    rw [hh]
    field_simp
  have h := finite_azuma_two_sided N label (fun n a => fiberMean (label n) f a-c) past d b h0
    (fun n x => by dsimp [past,d]; ring) (fun n x => rfl) hb
    (fun n x => fiberMean_increment_bound (label n) (label (n+1)) f (b n) (hb n) (href n) (hdiam n) x)
    (fun n a => fiberMean_refinement (label n) (label (n+1)) f (href n) a) B r hB hr hbudget
  simpa only [hlast'] using h

#print axioms fiberMean_refinement
#print axioms finite_exposure_azuma
end
end RosWeighted
