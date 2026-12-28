import RosWeightedCosRemainder
open Finset
namespace RosWeighted
noncomputable section

theorem product_difference_bound {I : Type} (S : Finset I) (f g : I → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 1) (hg : ∀ i ∈ S, |g i| ≤ 1) :
    |(∏ i ∈ S, f i)-(∏ i ∈ S, g i)| ≤ ∑ i ∈ S, |f i-g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hfi := hf i (mem_insert_self _ _)
    have hgi := hg i (mem_insert_self _ _)
    have hfS : ∀ j ∈ S, |f j| ≤ 1 := fun j hj => hf j (mem_insert_of_mem hj)
    have hgS : ∀ j ∈ S, |g j| ≤ 1 := fun j hj => hg j (mem_insert_of_mem hj)
    have hPg : |∏ j ∈ S, g j| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one (fun j _ => abs_nonneg _) hgS
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have he : f i*(∏ j ∈ S, f j)-g i*(∏ j ∈ S, g j) =
        f i*((∏ j ∈ S, f j)-(∏ j ∈ S, g j))+(f i-g i)*(∏ j ∈ S, g j) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hfi (abs_nonneg ((∏ j ∈ S, f j)-(∏ j ∈ S, g j)))
    have h2 := mul_le_mul_of_nonneg_left hPg (abs_nonneg (f i-g i))
    linarith [ih hfS hgS]

theorem finiteMean_nonneg {A : Type} [Fintype A] (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ finiteMean f := by
  unfold finiteMean
  exact div_nonneg (sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

theorem finiteMean_cos_abs_le_one {A : Type} [Fintype A] [Nonempty A] (u : A → ℝ) :
    |finiteMean (fun x => Real.cos (u x))| ≤ 1 := by
  unfold finiteMean
  have hA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [abs_div,abs_of_pos hA,div_le_one hA]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : A, (1:ℝ) := sum_le_sum fun x _ => Real.abs_cos_le_one _
    _ = _ := by simp [nsmul_eq_mul]

theorem gaussian_factor_remainder (v : ℝ) (hv : 0 ≤ v) (hv2 : v ≤ 2) :
    |(1-v/2)-Real.exp (-v/2)| ≤ v^2/4 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -v/2) (by rw [abs_of_nonpos (by linarith)]; linarith)
  rw [show (1-v/2)-Real.exp (-v/2) = -(Real.exp (-v/2)-1-(-v/2)) by ring,abs_neg]
  convert h using 1 <;> ring

theorem finiteMean_cos_gauss {A : Type} [Fintype A] [Nonempty A] (u : A → ℝ)
    (p a : ℝ) (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1)
    (hv : finiteMean (fun x => (u x)^2) ≤ 2) :
    |finiteMean (fun x => Real.cos (u x))-Real.exp (-finiteMean (fun x => (u x)^2)/2)| ≤
      a^2*finiteMean (fun x => (u x)^2)+3*a^(2-p)*finiteMean (fun x => |u x|^p)+
        (finiteMean (fun x => (u x)^2))^2/4 := by
  let v := finiteMean (fun x => (u x)^2)
  have hv0 : 0 ≤ v := finiteMean_nonneg _ (fun x => sq_nonneg _)
  have h1 := finiteMean_cos_remainder u p a hp ha ha1
  have h2 := gaussian_factor_remainder v hv0 hv
  exact (abs_sub_le _ (1-v/2) _).trans (add_le_add h1 h2)

#print axioms product_difference_bound
#print axioms finiteMean_cos_gauss
end
end RosWeighted
