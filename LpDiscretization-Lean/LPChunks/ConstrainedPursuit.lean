import LPChunks.BalanceIntegration
import LPChunks.CrossFamilies
import LPChunks.BalanceVariationNormals
import LPChunks.BalanceColumnAssembly
import LPChunks.CrossMatrixAssembly

open scoped BigOperators

namespace PTInterlace

/-- The unconstrained update in the exact pursuit, before projection. -/
theorem pursuit_energy_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g : E) :
    ‖x‖^2 - ‖x - (@inner ℝ E _ x g) • g‖^2 =
      (2 - ‖g‖^2) * (@inner ℝ E _ x g)^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem pursuit_energy_decrease
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g : E) (hg : ‖g‖ ≤ 1) :
    (@inner ℝ E _ x g)^2 + ‖x - (@inner ℝ E _ x g) • g‖^2 ≤ ‖x‖^2 := by
  have hg2 : ‖g‖^2 ≤ 1 := by
    nlinarith only [hg, norm_nonneg g, mul_nonneg (sub_nonneg.mpr hg) (norm_nonneg g)]
  have hm := mul_nonneg (sub_nonneg.mpr hg2)
    (sq_nonneg (@inner ℝ E _ x g))
  have he := pursuit_energy_identity x g
  nlinarith only [hm, he]

/-- The normal contribution to the projected step is paid from the
same squared-energy budget. -/
theorem pursuit_projection_energy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z v : E) (T b : ℝ)
    (hn : @inner ℝ E _ v (z-v) = T*b) :
    2*T*b + ‖v‖^2 ≤ ‖z‖^2 := by
  have he : ‖z‖^2 = ‖v‖^2 + 2*(@inner ℝ E _ v (z-v)) + ‖z-v‖^2 := by
    calc
      ‖z‖^2 = ‖v+(z-v)‖^2 := congrArg (fun t : E => ‖t‖^2) (by abel : z = v+(z-v))
      _ = _ := norm_add_sq_real _ _
  rw [hn] at he
  linarith only [he, sq_nonneg ‖z-v‖]

/-- One full step of the pursuit, including the projection. -/
theorem pursuit_full_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g v : E) (T b : ℝ) (hg : ‖g‖ ≤ 1)
    (hn : @inner ℝ E _ v (x - (@inner ℝ E _ x g) • g - v) = T*b) :
    (@inner ℝ E _ x g)^2 + 2*T*b + ‖v‖^2 ≤ ‖x‖^2 := by
  have h1 := pursuit_energy_decrease x g hg
  have h2 := pursuit_projection_energy (x - (@inner ℝ E _ x g) • g) v T b hn
  linarith only [h1, h2]

/-- Finite simultaneous budgets for the selected coefficients and the
normal costs; terminal energy is retained. -/
theorem pursuit_total_budget
    (energy c b : ℕ → ℝ) (T : ℝ) (n : ℕ)
    (h : ∀ k < n, c k ^ 2 + 2*T*b k + energy (k+1) ≤ energy k) :
    (∑ k ∈ Finset.range n, c k ^ 2) +
      2*T*(∑ k ∈ Finset.range n, b k) + energy n ≤ energy 0 := by
  have ht := finite_energy_telescope energy (fun k => c k ^ 2 + 2*T*b k) n
    (fun k hk => by simpa only [add_assoc] using h k hk)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using ht

/-- The threshold bound on the number of recorded occurrences. -/
theorem pursuit_occurrence_bound
    (c : ℕ → ℝ) (e : ℝ) (n : ℕ) (he : 0 < e)
    (hc : ∀ k < n, e < |c k|)
    (hs : (∑ k ∈ Finset.range n, c k ^ 2) ≤ 1) :
    (n : ℝ) * e^2 ≤ 1 := by
  calc
    (n : ℝ)*e^2 = ∑ _k ∈ Finset.range n, e^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range n, c k ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have h := hc k (Finset.mem_range.mp hk)
      have hm := mul_nonneg (sub_nonneg.mpr h.le)
        (add_nonneg (abs_nonneg (c k)) he.le)
      rw [← sq_abs (c k)]
      nlinarith only [hm]
    _ ≤ 1 := hs

#print axioms pursuit_energy_identity
#print axioms pursuit_energy_decrease
#print axioms pursuit_projection_energy
#print axioms pursuit_full_step
#print axioms pursuit_total_budget
#print axioms pursuit_occurrence_bound


/-- Separate both costs in the simultaneous unit-energy budget. -/
theorem pursuit_normal_budget
    (c b : ℕ → ℝ) (T E : ℝ) (n : ℕ) (hT : 0 < T)
    (hE : 0 ≤ E)
    (h : (∑ k ∈ Finset.range n, c k ^ 2) +
      2*T*(∑ k ∈ Finset.range n, b k) + E ≤ 1) :
    (∑ k ∈ Finset.range n, b k) ≤ 1/(2*T) := by
  have hs : 0 ≤ ∑ k ∈ Finset.range n, c k ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg (c k))
  apply (le_div_iff₀ (by positivity : 0 < 2*T)).2
  nlinarith only [h, hs, hE]

/-- The pointwise residual after adding the normal error and the
difference between the original test and the first mean. -/
theorem pursuit_residual_bound (d r b e : ℝ)
    (hd : |d| ≤ e) (hr : |r| ≤ e) (hb : |b| ≤ e/2) :
    |d+r+b| ≤ 5*e/2 := by
  have h1 := abs_add_le d r
  have h2 := abs_add_le (d+r) b
  linarith only [hd, hr, hb, h1, h2]

/-- The terminal identity for each label, obtained by applying the
Gram decomposition to the accumulated coefficient vector. -/
theorem pursuit_terminal_coordinate {I : Type*} [Fintype I]
    (B H : I → I → ℝ) (c b : I → ℝ) (v x : I → ℝ)
    (i : I)
    (h : v i = x i + ∑ j, (B i j+2*H i j)*(c j+b j)) :
    v i = (∑ j, B i j*c j) + 2*(∑ j, H i j*(c j+b j)) +
      x i + ∑ j, B i j*b j := by
  have hs : (∑ j, (B i j+2*H i j)*(c j+b j)) =
      ∑ j, (B i j*c j+B i j*b j+2*(H i j*(c j+b j))) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [h]

#print axioms pursuit_normal_budget
#print axioms pursuit_residual_bound
#print axioms pursuit_terminal_coordinate


/-- An exact finite trajectory, keeping its length as part of the
statement. The relation may contain the anchor and normal witnesses. -/
def finiteDescentChain {X : Type*} (step : X → X → Prop) :
    ℕ → X → X → Prop
  | 0, x, y => x = y
  | n+1, x, z => ∃ y, finiteDescentChain step n x y ∧ step y z

theorem finite_descent_chain_energy {X : Type*}
    (step : X → X → Prop) (energy : X → ℝ) (delta : ℝ)
    (hstep : ∀ x y, step x y → energy y+delta ≤ energy x)
    (n : ℕ) (x y : X) (h : finiteDescentChain step n x y) :
    energy y+(n : ℝ)*delta ≤ energy x := by
  induction n generalizing y with
  | zero =>
    change x = y at h
    subst y
    simp
  | succ n ih =>
    change ∃ z, finiteDescentChain step n x z ∧ step z y at h
    obtain ⟨z, hz, hzy⟩ := h
    have hp := ih z hz
    have hs := hstep z y hzy
    rw [Nat.cast_succ]
    linarith only [hp, hs]

/-- Either a terminal state has been reached before n steps,
or a trajectory of exactly n steps can be constructed. -/
theorem finite_descent_or_chain {X : Type*}
    (step : X → X → Prop) (terminal : X → Prop)
    (hnext : ∀ x, ¬ terminal x → ∃ y, step x y)
    (x : X) (n : ℕ) :
    (∃ k < n, ∃ y, finiteDescentChain step k x y ∧ terminal y) ∨
      ∃ y, finiteDescentChain step n x y := by
  classical
  induction n with
  | zero =>
    right
    exact ⟨x, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, hk, y, hpath, hy⟩ | ⟨y, hpath⟩
    · left
      exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n), y, hpath, hy⟩
    · by_cases hy : terminal y
      · left
        exact ⟨n, Nat.lt_succ_self n, y, hpath, hy⟩
      · obtain ⟨z, hz⟩ := hnext y hy
        right
        exact ⟨z, y, hpath, hz⟩

/-- Termination of a descent procedure with a fixed positive
energy decrease. This constructs a finite terminal trajectory,
rather than merely bounding the length of a hypothetical trajectory. -/
theorem finite_descent_terminal {X : Type*}
    (step : X → X → Prop) (terminal : X → Prop)
    (energy : X → ℝ) (delta : ℝ)
    (hd : 0 < delta) (henergy : ∀ x, 0 ≤ energy x)
    (hstep : ∀ x y, step x y → energy y+delta ≤ energy x)
    (hnext : ∀ x, ¬ terminal x → ∃ y, step x y)
    (x : X) :
    ∃ n y, finiteDescentChain step n x y ∧ terminal y ∧
      energy y+(n : ℝ)*delta ≤ energy x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (energy x/delta)
  have hlarge : energy x < (N : ℝ)*delta := (div_lt_iff₀ hd).mp hN
  rcases finite_descent_or_chain step terminal hnext x N with
    ⟨n, _hn, y, hpath, hy⟩ | ⟨y, hpath⟩
  · exact ⟨n, y, hpath, hy,
      finite_descent_chain_energy step energy delta hstep n x y hpath⟩
  · have hbound := finite_descent_chain_energy step energy delta hstep N x y hpath
    exfalso
    linarith only [hbound, henergy y, hlarge]

/-- One actual constrained pursuit move, with the anchor and the
normal coefficient vector included in its existential witnesses.
The function cost is the dual norm in the manuscript. -/
def constrainedMove {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I]
    (C : Set E) (G : I → E) (cost : (I → ℝ) → ℝ)
    (e T : ℝ) (x y : C) : Prop :=
  ∃ i : I, e < |@inner ℝ E _ (x : E) (G i)| ∧
    ∃ beta : I → ℝ,
      (x : E) - (@inner ℝ E _ (x : E) (G i)) • G i - (y : E) =
        ∑ j, beta j • G j ∧
      @inner ℝ E _ (y : E)
        ((x : E) - (@inner ℝ E _ (x : E) (G i)) • G i - (y : E)) =
        T*cost beta

theorem constrained_move_energy {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I]
    (C : Set E) (G : I → E) (cost : (I → ℝ) → ℝ)
    (e T : ℝ) (he : 0 < e) (hT : 0 ≤ T)
    (hG : ∀ i, ‖G i‖ ≤ 1) (hc : ∀ b, 0 ≤ cost b)
    (x y : C) (hm : constrainedMove C G cost e T x y) :
    ‖(y : E)‖^2+e^2 ≤ ‖(x : E)‖^2 := by
  obtain ⟨i, hi, b, _, hn⟩ := hm
  have h := pursuit_full_step (x : E) (G i) (y : E) T (cost b) (hG i) hn
  have hsq : e^2 ≤ (@inner ℝ E _ (x : E) (G i))^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hi.le)
      (add_nonneg (abs_nonneg (@inner ℝ E _ (x : E) (G i))) he.le)
    rw [← sq_abs (@inner ℝ E _ (x : E) (G i))]
    nlinarith only [hp]
  have hb := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hT) (hc b)
  linarith only [h, hsq, hb]

/-- The finite constrained pursuit exists under the precise projection
and normal representation obligation. The terminal vector is feasible
because all states belong to C. The proof also bounds its remaining
energy and the number of actual steps simultaneously. -/
theorem constrained_pursuit_terminates {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I]
    (C : Set E) (G : I → E) (cost : (I → ℝ) → ℝ)
    (e T : ℝ) (he : 0 < e) (hT : 0 ≤ T)
    (hG : ∀ i, ‖G i‖ ≤ 1) (hc : ∀ b, 0 ≤ cost b)
    (hproj : ∀ (x : C) (i : I), e < |@inner ℝ E _ (x : E) (G i)| →
      ∃ y : C, ∃ b : I → ℝ,
        (x : E) - (@inner ℝ E _ (x : E) (G i)) • G i - (y : E) =
          ∑ j, b j • G j ∧
        @inner ℝ E _ (y : E)
          ((x : E) - (@inner ℝ E _ (x : E) (G i)) • G i - (y : E)) =
          T*cost b)
    (x : C) :
    ∃ (n : ℕ) (y : C), finiteDescentChain (constrainedMove C G cost e T) n x y ∧
      (∀ i, |@inner ℝ E _ (y : E) (G i)| ≤ e) ∧
      ‖(y : E)‖^2+(n : ℝ)*e^2 ≤ ‖(x : E)‖^2 := by
  classical
  apply finite_descent_terminal (constrainedMove C G cost e T)
    (fun y : C => ∀ i, |@inner ℝ E _ (y : E) (G i)| ≤ e)
    (fun y : C => ‖(y : E)‖^2) (e^2) (by positivity)
    (fun y => sq_nonneg ‖(y : E)‖)
    (constrained_move_energy C G cost e T he hT hG hc) _ x
  intro z hz
  have hbad : ∃ i : I, e < |@inner ℝ E _ (z : E) (G i)| := by
    by_contra hn
    apply hz
    intro i
    exact le_of_not_gt (fun hi => hn ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hbad
  obtain ⟨y, b, hb, hn⟩ := hproj z i hi
  exact ⟨y, i, hi, b, hb, hn⟩

#print axioms finite_descent_chain_energy
#print axioms finite_descent_or_chain
#print axioms finite_descent_terminal
#print axioms constrained_move_energy
#print axioms constrained_pursuit_terminates


/-- The existence and variational inequality of the projection
are obtained directly from Mathlib v4.19.0. -/
theorem convex_projection_exists {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) (hC : C.Nonempty)
    (hcomp : IsComplete C) (hconv : Convex ℝ C) (z : E) :
    ∃ v ∈ C, (‖z-v‖ = ⨅ w : C, ‖z-(w : E)‖) ∧
      ∀ w ∈ C, @inner ℝ E _ (z-v) (w-v) ≤ 0 := by
  obtain ⟨v, hv, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hC hcomp hconv z
  exact ⟨v, hv, hmin,
    (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hmin⟩

/-- When zero lies in the constraint body, the variational
characterization bounds the energy of the metric projection. -/
theorem convex_projection_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (hzero : (0 : E) ∈ C) (z : E) :
    ∃ v ∈ C, (‖z-v‖ = ⨅ w : C, ‖z-(w : E)‖) ∧
      ‖v‖^2+‖z-v‖^2 ≤ ‖z‖^2 := by
  obtain ⟨v, hv, hmin, hvar⟩ :=
    convex_projection_exists C ⟨0, hzero⟩ hcomp hconv z
  have h := hvar 0 hzero
  rw [zero_sub, inner_neg_right] at h
  have hsym : @inner ℝ E _ v (z-v) = @inner ℝ E _ (z-v) v :=
    real_inner_comm (z-v) v
  have he : ‖z‖^2 = ‖v‖^2+2*(@inner ℝ E _ v (z-v))+‖z-v‖^2 := by
    calc
      ‖z‖^2 = ‖v+(z-v)‖^2 :=
        congrArg (fun t : E => ‖t‖^2) (by abel : z = v+(z-v))
      _ = _ := norm_add_sq_real _ _
  exact ⟨v, hv, hmin, by linarith only [h, hsym, he]⟩

#print axioms convex_projection_exists
#print axioms convex_projection_energy

end PTInterlace

