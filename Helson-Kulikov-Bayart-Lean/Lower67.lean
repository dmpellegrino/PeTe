import SliceBound65
noncomputable section
namespace Helson
open MvPolynomial Finset
variable {n : ℕ}

def index67 (s : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i ∈ s then 1 else 0)

theorem index_support67 (s : Finset (Fin n)) : (index67 s).support = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [Finsupp.mem_support_iff,index67,hi]

theorem index_inj67 : Function.Injective (index67 (n := n)) := by
  intro s t e
  rw [← index_support67 s,← index_support67 t,e]

theorem index_degree67 (s : Finset (Fin n)) : (index67 s).degree = s.card := by
  rw [Finsupp.degree,index_support67]
  calc
    _ = ∑ _i ∈ s, (1:ℕ) := Finset.sum_congr rfl fun i hi => by simp [index67,hi]
    _ = _ := by simp

def indices67 (n m : ℕ) := (powersetCard m (univ : Finset (Fin n))).image index67

def kwapien67 (n m : ℕ) (c : ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ a ∈ indices67 n m, monomial a c

theorem kwapien_homogeneous67 (n m : ℕ) (c : ℂ) : (kwapien67 n m c).IsHomogeneous m := by
  apply IsHomogeneous.sum
  intro a ha
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
  exact isHomogeneous_monomial c ((index_degree67 s).trans (mem_powersetCard.mp hs).2)

theorem kwapien_coeff67 (n m : ℕ) (c : ℂ) (a : Fin n →₀ ℕ) :
    coeff a (kwapien67 n m c) = if a ∈ indices67 n m then c else 0 := by
  rw [kwapien67,coeff_sum]
  simp only [coeff_monomial,sum_ite_eq']

theorem kwapien_mass67 (n m : ℕ) {c : ℂ} (hc : c ≠ 0) (w : ℝ) :
    (∑ a ∈ (kwapien67 n m c).support, coeffMass64 w (kwapien67 n m c) a) =
      (n.choose m : ℝ) * (‖c‖^2 / (1+w)^m) := by
  have h : (kwapien67 n m c).support = indices67 n m := by
    ext a
    by_cases ha : a ∈ indices67 n m <;> simp [MvPolynomial.mem_support_iff,kwapien_coeff67,ha,hc]
  have e : (indices67 n m).card = n.choose m := by
    rw [indices67,card_image_of_injective _ index_inj67,card_powersetCard,card_univ,Fintype.card_fin]
  rw [h,← e,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro a ha
  rw [coeffMass64,kwapien_coeff67,if_pos ha]
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
  have hd : ∑ j, index67 s j = m := by
    have hh := (index_degree67 s).trans (mem_powersetCard.mp hs).2
    rw [Finsupp.degree] at hh
    refine Eq.trans (Finset.sum_subset (subset_univ (index67 s).support) ?_).symm hh
    intro j _ hj
    simpa [Finsupp.mem_support_iff] using hj
  rw [squarefree (fun j => index67 s j) (fun i => by
    by_cases hi : i ∈ s <;> simp [index67,hi]),hd]

#print axioms kwapien_homogeneous67
#print axioms kwapien_mass67
end Helson
