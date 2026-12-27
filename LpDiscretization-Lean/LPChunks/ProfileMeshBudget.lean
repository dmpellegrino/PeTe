import LPChunks.LayerEncoding
import LPChunks.RecordColoringBound

open scoped BigOperators

namespace PTWeightedRecord
open Finset PTGraphs

/-- An additive charge for the mesh is paid once per record. -/
noncomputable def meshThreshold (q E : ℝ) : ℝ :=
  Real.sqrt (16 * (E - Real.log q))

theorem mesh_threshold_mass (q E : ℝ) (hq : 0 < q) :
    Real.exp (-(meshThreshold q E)^2/16) ≤ Real.exp (-E)*q := by
  calc
    _ ≤ Real.exp (-E + Real.log q) := by
      apply Real.exp_le_exp.mpr
      unfold meshThreshold
      have hs (x : ℝ) : x ≤ (Real.sqrt x)^2 := by
        rcases le_total 0 x with hx | hx
        · exact (Real.sq_sqrt hx).symm.le
        · exact hx.trans (sq_nonneg _)
      linarith only [hs (16*(E - Real.log q))]
    _ = _ := by rw [Real.exp_add,Real.exp_log hq]

/-- Repeated roots can only increase the sum on the right. -/
theorem mesh_rooted_budget {I H : Type*} [Fintype I] [DecidableEq H]
    (F : I → Finset H) (E : H → ℝ) (q : ℝ) (hq : 0 < q)
    (hmass : ∀ i, (∑ r ∈ F i, Real.exp (-E r)) ≤ 1) :
    (∑ r ∈ univ.biUnion F, Real.exp (-(meshThreshold q (E r))^2/16)) ≤
      (Fintype.card I : ℝ)*q := by
  have h : (∑ r ∈ univ.biUnion F, Real.exp (-E r)) ≤ (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ i, ∑ r ∈ F i, Real.exp (-E r) :=
        union_mass_le _ _ _ (fun _ => Real.exp_nonneg _)
      _ ≤ ∑ _i : I, (1:ℝ) := sum_le_sum (fun i _ => hmass i)
      _ = _ := by simp
  calc
    _ ≤ ∑ r ∈ univ.biUnion F, Real.exp (-E r)*q :=
      sum_le_sum (fun r _ => mesh_threshold_mass q (E r) hq)
    _ = (∑ r ∈ univ.biUnion F, Real.exp (-E r))*q := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h hq.le

/-- Both resolutions are encoded in the same dictionary.
For a mesh h = τ t the total exponential mass is at most M h² / 256. -/
theorem paired_mesh_budget {I J : Type*} [Fintype I] [Fintype J]
    (F G : I → Finset (ProfiledRecord I J)) (f : ℝ → ℝ)
    (K D : ℕ) (L : J → ℝ) (h : ℝ) (hh : 0 < h)
    (hF : ∀ i, ∑ r ∈ F i, Real.exp (-layerCost L r.2) ≤ 1)
    (hG : ∀ i, ∑ r ∈ G i, Real.exp (-layerCost L r.2) ≤ 1)
    (hnF : ∀ i, ∀ r ∈ F i, r.2 ≠ 0)
    (hnG : ∀ i, ∀ r ∈ G i, r.2 ≠ 0)
    (hL : ∀ j, Real.log (2*(1+(K : ℝ)*((D : ℝ)+1))) ≤ L j) :
    letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
    (∑ r ∈ univ.biUnion (pairedRootedDictionary F G f K D),
      Real.exp (-(meshThreshold (h^2/256) (layerCost (2 • L) r.2))^2/16)) ≤
        (Fintype.card I : ℝ)*h^2/256 := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  have hb := mesh_rooted_budget (pairedRootedDictionary F G f K D)
    (fun r => layerCost (2 • L) r.2) (h^2/256) (by positivity)
    (paired_rooted_dictionary_mass F G f K D L hF hG hnF hnG hL)
  exact hb.trans_eq (by ring)

/-- The cost of the mesh is proportional to the number of realized
records. The entropy term uses the individual layer multiplicities. -/
theorem mesh_squared_budget {C J : Type*} [Fintype C] [Fintype J]
    (nu : C → J → ℕ) (K : J → ℕ) (L : J → ℝ) (q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hL : ∀ j, 0 ≤ L j)
    (hK : ∀ j, (∑ c, nu c j) ≤ K j) :
    (∑ c, (meshThreshold q (layerCost L (nu c)))^2) ≤
      16*((∑ j, (K j : ℝ)*L j) - (Fintype.card C : ℝ)*Real.log q) := by
  have hsum : (∑ c, layerCost L (nu c)) ≤ ∑ j, (K j : ℝ)*L j := by
    unfold layerCost
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [← sum_mul]
    have hk : (∑ c, (nu c j : ℝ)) ≤ (K j : ℝ) := by exact_mod_cast hK j
    exact mul_le_mul_of_nonneg_right hk (hL j)
  have hs (c : C) : (meshThreshold q (layerCost L (nu c)))^2 =
      16*(layerCost L (nu c) - Real.log q) := by
    have he : 0 ≤ layerCost L (nu c) :=
      sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hL j))
    exact Real.sq_sqrt (mul_nonneg (by norm_num)
      (sub_nonneg.mpr ((Real.log_nonpos hq.le hq1).trans he)))
  simp_rw [hs]
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hsum le_rfl) (by norm_num)

/-- Discrepancy of one test including its terminal residual. -/
theorem mesh_coloring_bound {C J : Type*} [Fintype C] [Fintype J]
    (nu : C → J → ℕ) (K : J → ℕ) (L : J → ℝ) (q : ℝ)
    (d a : C → ℝ) (E r R : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hL : ∀ j, 0 ≤ L j)
    (hK : ∀ j, (∑ c, nu c j) ≤ K j)
    (ha : ∀ c, 0 ≤ a c)
    (hd : ∀ c, |d c| ≤ meshThreshold q (layerCost L (nu c))*a c)
    (hE : (∑ c, (a c)^2) ≤ E) (hr : |r| ≤ R) :
    |(∑ c, d c)+r| ≤
      Real.sqrt ((16*((∑ j, (K j : ℝ)*L j) - (Fintype.card C : ℝ)*Real.log q))*E)+R :=
  coloring_record_with_residual d (fun c => meshThreshold q (layerCost L (nu c)))
    a _ E r R (fun _ => Real.sqrt_nonneg _) ha hd
    (mesh_squared_budget nu K L q hq hq1 hL hK) hE hr

#print axioms mesh_threshold_mass
#print axioms mesh_rooted_budget
#print axioms paired_mesh_budget
#print axioms mesh_squared_budget
#print axioms mesh_coloring_bound

/-- A uniform estimate for the squared dyadic heights, including
the empty range. -/
theorem mesh_height_sum (m : ℕ) :
    (∑ i ∈ range m, (1/(2:ℝ)^i)^2) ≤ 2 := by
  have aux (n : ℕ) :
      (∑ i ∈ range n, (1/(2:ℝ)^i)^2) + 2*(1/(2:ℝ)^n)^2 ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have he : 1/(2:ℝ)^(n+1) = (1/(2:ℝ)^n)/2 := by
        rw [pow_succ]
        field_simp
      rw [sum_range_succ, he]
      linarith only [ih, sq_nonneg (1/(2:ℝ)^n)]
  linarith only [aux m, sq_nonneg (1/(2:ℝ)^m)]

/-- Summing the paired budgets over the actual dyadic meshes.
The upper bound is independent of both truncation indices. -/
theorem mesh_grid_budget (M m v : ℕ) (P : ℕ → ℕ → ℝ)
    (hP : ∀ i ∈ range v, ∀ j ∈ range m,
      P i j ≤ (M:ℝ)*(1/(256*2^i)*(1/2^j))^2/256) :
    (∑ i ∈ range v, ∑ j ∈ range m, P i j) ≤ (M:ℝ)/64 := by
  let b := fun i : ℕ => (1/(2:ℝ)^i)^2
  have hb (i : ℕ) : 0 ≤ b i := sq_nonneg _
  have hrow (i : ℕ) (hi : i ∈ range v) :
      (∑ j ∈ range m, P i j) ≤ (M:ℝ)/128*b i := by
    have hi' : (1:ℝ)/(256*2^i) ≤ 1/2^i :=
      one_div_le_one_div_of_le (by positivity)
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    calc
      _ ≤ ∑ j ∈ range m, ((M:ℝ)/256*b i)*b j := by
        apply sum_le_sum
        intro j hj
        refine (hP i hi j hj).trans ?_
        rw [mul_pow]
        calc
          _ ≤ (M:ℝ)*(b i*b j)/256 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi' 2)
                (hb j)) (Nat.cast_nonneg M)) (by norm_num)
          _ = _ := by ring
      _ = ((M:ℝ)/256*b i)*(∑ j ∈ range m, b j) := by rw [mul_sum]
      _ ≤ ((M:ℝ)/256*b i)*2 :=
        mul_le_mul_of_nonneg_left (mesh_height_sum m)
          (mul_nonneg (by positivity) (hb i))
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ range v, (M:ℝ)/128*b i := sum_le_sum hrow
    _ = (M:ℝ)/128*(∑ i ∈ range v, b i) := by rw [mul_sum]
    _ ≤ (M:ℝ)/128*2 := mul_le_mul_of_nonneg_left (mesh_height_sum v) (by positivity)
    _ = _ := by ring

#print axioms mesh_height_sum
#print axioms mesh_grid_budget

/-- The exponential mass of the paired constraints, together with
the two families at threshold zero, fits the Lovett--Meka bound. -/
theorem paired_mesh_total_budget {I J : Type*} [Fintype I] [Fintype J]
    (m v : ℕ) (F G : ℕ → ℕ → I → Finset (ProfiledRecord I J))
    (f : ℕ → ℝ → ℝ) (K D : ℕ → ℕ → ℕ) (L : ℕ → ℕ → J → ℝ)
    (outside costs : ℕ)
    (ho : (outside : ℝ) ≤ (Fintype.card I : ℝ)/128)
    (hc : (costs : ℝ) ≤ (Fintype.card I : ℝ)/128)
    (hF : ∀ i ∈ range v, ∀ j ∈ range m, ∀ k,
      (∑ r ∈ F i j k, Real.exp (-layerCost (L i j) r.2)) ≤ 1)
    (hG : ∀ i ∈ range v, ∀ j ∈ range m, ∀ k,
      (∑ r ∈ G i j k, Real.exp (-layerCost (L i j) r.2)) ≤ 1)
    (hnF : ∀ i ∈ range v, ∀ j ∈ range m, ∀ k, ∀ r ∈ F i j k, r.2 ≠ 0)
    (hnG : ∀ i ∈ range v, ∀ j ∈ range m, ∀ k, ∀ r ∈ G i j k, r.2 ≠ 0)
    (hL : ∀ i ∈ range v, ∀ j ∈ range m, ∀ k,
      Real.log (2*(1+(K i j : ℝ)*((D i j : ℝ)+1))) ≤ L i j k) :
    letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
    let h := fun i j : ℕ => (1:ℝ)/(256*2^i)*(1/2^j)
    let A := fun i j => univ.biUnion
      (pairedRootedDictionary (F i j) (G i j) (f j) (K i j) (D i j))
    (∑ i ∈ range v, ∑ j ∈ range m, ∑ r ∈ A i j,
      Real.exp (-(meshThreshold ((h i j)^2/256) (layerCost (2 • L i j) r.2))^2/16))
      + (outside : ℝ) + (costs : ℝ) ≤ (Fintype.card I : ℝ)/16 := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  let h := fun i j : ℕ => (1:ℝ)/(256*2^i)*(1/2^j)
  let A := fun i j => univ.biUnion
    (pairedRootedDictionary (F i j) (G i j) (f j) (K i j) (D i j))
  let P := fun i j => ∑ r ∈ A i j,
    Real.exp (-(meshThreshold ((h i j)^2/256) (layerCost (2 • L i j) r.2))^2/16)
  have hb : (∑ i ∈ range v, ∑ j ∈ range m, P i j) ≤ (Fintype.card I : ℝ)/64 := by
    apply mesh_grid_budget
    intro i hi j hj
    exact paired_mesh_budget (F i j) (G i j) (f j) (K i j) (D i j)
      (L i j) (h i j) (by dsimp [h]; positivity)
      (hF i hi j hj) (hG i hi j hj) (hnF i hi j hj) (hnG i hi j hj) (hL i hi j hj)
  exact PTPaired.paired_total_constraint_budget _ _ _ _ (Nat.cast_nonneg _) hb ho hc

#print axioms paired_mesh_total_budget

/-- The threshold used for the global mass is bounded by the threshold
in the band energy estimate for every realized nonzero profile. -/
theorem mesh_threshold_comparison {J : Type*} [Fintype J]
    (L : J → ℝ) (a : J → ℕ) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (ha : a ≠ 0) :
    meshThreshold q (layerCost L a) ≤
      Real.sqrt (32*layerCost (fun j => max (L j) (-Real.log q)) a) := by
  let W := fun j => max (L j) (-Real.log q)
  have hm : layerCost L a ≤ layerCost W a := by
    unfold layerCost
    exact sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  have hc : -Real.log q ≤ layerCost W a :=
    nonzero_layer_cost_lower W a (-Real.log q)
      (neg_nonneg.mpr (Real.log_nonpos hq.le hq1)) (fun _ => le_max_right _ _) ha
  change Real.sqrt (16*(layerCost L a - Real.log q)) ≤ Real.sqrt (32*layerCost W a)
  apply Real.sqrt_le_sqrt
  linarith only [hm,hc]

#print axioms mesh_threshold_comparison

end PTWeightedRecord

