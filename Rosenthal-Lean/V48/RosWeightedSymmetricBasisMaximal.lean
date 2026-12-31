import RosWeightedSymmetricBasisMinimum
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem euclideanFitsSpace_dimension_le (b : Basis (Fin n) ℝ E) (d : ℝ) (k : ℕ)
    (hs : EuclideanFitsSpace E d k) : k ≤ n := by
  obtain ⟨a,ha,V,hV⟩ := hs
  have hz (u : Fin k → ℝ) (hu : V u=0) : u=0 := by
    have hh := (hV u).1
    rw [hu,norm_zero] at hh
    have hs0 : Real.sqrt (∑ i, (u i)^2)=0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (Real.sqrt_nonneg (∑ i, (u i)^2)) (Ne.symm hne)
      exact not_lt_of_ge hh (mul_pos ha hpos)
    have hsum : (∑ i, (u i)^2)=0 :=
      le_antisymm (Real.sqrt_eq_zero'.mp hs0) (sum_nonneg fun i _ => sq_nonneg _)
    have hh := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) => sq_nonneg (u i))).mp hsum
    funext i
    have hi := hh i (mem_univ i)
    change u i=0
    nlinarith
  have hinj : Function.Injective V := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,hxy,sub_self]
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi,Module.finrank_eq_card_basis b,Fintype.card_fin,Fintype.card_fin] at hdim
  exact hdim

theorem maximalEuclideanSection_exists (b : Basis (Fin n) ℝ E) :
    ∃ k : ℕ, MaximalEuclideanSection E k := by
  classical
  let P := EuclideanFitsSpace E 2
  have h0 : P 0 := by
    refine ⟨1,by norm_num,0,?_⟩
    intro u
    simp
  let k := Nat.findGreatest P n
  refine ⟨k,Nat.findGreatest_spec (Nat.zero_le n) h0,?_⟩
  intro j hj
  exact Nat.le_findGreatest (euclideanFitsSpace_dimension_le b 2 j hj) hj

theorem maximalEuclideanSection_unique {k j : ℕ}
    (hk : MaximalEuclideanSection E k) (hj : MaximalEuclideanSection E j) : k=j :=
  le_antisymm (hj.2 k hk.1) (hk.2 j hj.1)

#print axioms euclideanFitsSpace_dimension_le
#print axioms maximalEuclideanSection_exists
#print axioms maximalEuclideanSection_unique
end
end RosWeighted
