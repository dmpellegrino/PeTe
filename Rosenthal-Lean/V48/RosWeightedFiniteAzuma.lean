import RosWeightedFiniteHoeffding
open Finset
namespace RosWeighted
noncomputable section
variable {Ω L : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype L] [DecidableEq L]

theorem finite_azuma_mgf (N : ℕ) (label : ℕ → Ω → L) (g : ℕ → L → ℝ)
    (past : ℕ → Ω → ℝ) (d : ℕ → Ω → ℝ) (b : ℕ → ℝ)
    (hstart : ∀ x, past 0 x = 0)
    (hstep : ∀ n x, past (n+1) x = past n x+d n x)
    (hfactor : ∀ n x, past n x = g n (label n x))
    (hb : ∀ n, 0 ≤ b n) (hbound : ∀ n x, |d n x| ≤ b n)
    (hcenter : ∀ n a, ∑ x ∈ univ.filter (fun x => label n x = a), d n x = 0)
    (t : ℝ) :
    (∑ x : Ω, Real.exp (t*past N x))/(Fintype.card Ω:ℝ) ≤
      Real.exp (t^2*(∑ n ∈ range N, (b n)^2)/2) := by
  classical
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  induction N with
  | zero =>
    simp [hstart,hc.ne']
  | succ N ih =>
    have h := finite_conditional_hoeffding (label N) (g N) (d N) (b N) t (hb N) (hbound N) (hcenter N)
    simp_rw [← hfactor,← hstep] at h
    rw [sum_range_succ]
    calc
      _ ≤ Real.exp (t^2*(b N)^2/2) * ((∑ x : Ω, Real.exp (t*past N x))/(Fintype.card Ω:ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right h hc.le
      _ ≤ Real.exp (t^2*(b N)^2/2)*Real.exp (t^2*(∑ n ∈ range N, (b n)^2)/2) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem finite_azuma_two_sided (N : ℕ) (label : ℕ → Ω → L) (g : ℕ → L → ℝ)
    (past : ℕ → Ω → ℝ) (d : ℕ → Ω → ℝ) (b : ℕ → ℝ)
    (hstart : ∀ x, past 0 x = 0)
    (hstep : ∀ n x, past (n+1) x = past n x+d n x)
    (hfactor : ∀ n x, past n x = g n (label n x))
    (hb : ∀ n, 0 ≤ b n) (hbound : ∀ n x, |d n x| ≤ b n)
    (hcenter : ∀ n a, ∑ x ∈ univ.filter (fun x => label n x = a), d n x = 0)
    (B r : ℝ) (hB : 0 < B) (hr : 0 < r)
    (hbudget : ∑ n ∈ range N, (b n)^2 ≤ B) :
    RosUnion.mass (univ.filter fun x => r ≤ |past N x|) ≤
      2*Real.exp (-r^2/(2*B)) := by
  classical
  let t := r/B
  have ht : 0 < t := div_pos hr hB
  have hm (s : ℝ) : (∑ x : Ω, Real.exp (s*past N x))/(Fintype.card Ω:ℝ) ≤
      Real.exp (s^2*B/2) :=
    (finite_azuma_mgf N label g past d b hstart hstep hfactor hb hbound hcenter s).trans
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hbudget (sq_nonneg s)]))
  have hPos := finite_exp_markov (fun x : Ω => t*past N x) (t*r) (t^2*B/2) (hm t)
  have hNeg := finite_exp_markov (fun x : Ω => (-t)*past N x) (t*r) ((-t)^2*B/2) (hm (-t))
  have he : t^2*B/2-t*r = -r^2/(2*B) := by dsimp [t]; field_simp; ring
  rw [he] at hPos
  rw [neg_sq,he] at hNeg
  let E := univ.filter fun x : Ω => t*r ≤ t*past N x
  let F := univ.filter fun x : Ω => t*r ≤ (-t)*past N x
  have hsub : (univ.filter fun x => r ≤ |past N x|) ⊆ E ∪ F := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    apply mem_union.mpr
    rcases le_total 0 (past N x) with h | h
    · left
      exact mem_filter.mpr ⟨mem_univ _,mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg h] using hh) ht.le⟩
    · right
      have hh' := (mul_le_mul_of_nonneg_left (by simpa [abs_of_nonpos h] using hh : r ≤ -past N x) ht.le)
      exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
  have hcard := (card_le_card hsub).trans (card_union_le E F)
  have hmass : RosUnion.mass (univ.filter fun x => r ≤ |past N x|) ≤ RosUnion.mass E+RosUnion.mass F := by
    unfold RosUnion.mass
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hcard
  change RosUnion.mass E ≤ _ at hPos
  change RosUnion.mass F ≤ _ at hNeg
  exact hmass.trans (by linarith [hPos,hNeg])

#print axioms finite_azuma_mgf
#print axioms finite_azuma_two_sided
end
end RosWeighted
