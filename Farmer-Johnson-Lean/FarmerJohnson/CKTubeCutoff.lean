import FarmerJohnson.CKTubeExtension
import FarmerJohnson.CKCutoffEstimate
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace FarmerJohnson.CK
open Set Metric
noncomputable section
variable {E G X : Type*} [MetricSpace E] [MetricSpace G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def tubeCutoff (t : E → ℝ) (ρ : ℝ) (f : {x // t x ≤ ρ} → X) (x : E) : X :=
  if h : t x ≤ ρ then (1-t x/ρ) • f ⟨x,h⟩ else 0

theorem tube_cutoff_lipschitz (t : E → ℝ) (ρ B : ℝ) (hρ : 0<ρ)
    (ht0 : ∀ x, 0≤t x) (ht : LipschitzWith 1 t) (hB : 0≤B)
    (L : NNReal) (f : {x // t x ≤ ρ} → X) (hfB : ∀ x, ‖f x‖≤B)
    (hfL : LipschitzWith L f) :
    ∀ x y, dist (tubeCutoff t ρ f x) (tubeCutoff t ρ f y) ≤ ((L:ℝ)+B/ρ)*dist x y := by
  intro x y
  let K : NNReal := ⟨ρ⁻¹,inv_nonneg.mpr hρ.le⟩
  let θ (u : {x // t x ≤ ρ}) := 1-t u.val/ρ
  have hθunit (u : {x // t x ≤ ρ}) : 0≤θ u ∧ θ u≤1 := by
    dsimp [θ]
    have hh := (div_le_iff₀ hρ).2 (by simpa using u.property : t u.val ≤ 1*ρ)
    have hp := div_nonneg (ht0 u.val) hρ.le
    constructor <;> linarith
  have hθ : LipschitzWith K θ := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have hd : |t u.val-t v.val| ≤ dist u.val v.val := by simpa [Real.dist_eq] using ht.dist_le_mul u.val v.val
    rw [Real.dist_eq]
    change |(1-t u.val/ρ)-(1-t v.val/ρ)| ≤ ρ⁻¹*dist u.val v.val
    rw [show (1-t u.val/ρ)-(1-t v.val/ρ) = (t v.val-t u.val)/ρ by ring,abs_div,abs_sub_comm,abs_of_pos hρ,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hd hρ.le
  have hcross (u v : E) (hu : t u ≤ ρ) (hv : ¬ t v ≤ ρ) :
      ‖(1-t u/ρ) • f ⟨u,hu⟩‖ ≤ ((L:ℝ)+B/ρ)*dist u v := by
    have htd : |t u-t v| ≤ dist u v := by simpa [Real.dist_eq] using ht.dist_le_mul u v
    have hd : ρ-t u ≤ dist u v := by
      have hh := (abs_le.mp htd).1
      linarith [lt_of_not_ge hv]
    have ha : 1-t u/ρ ≤ dist u v/ρ := by
      apply (le_div_iff₀ hρ).2
      have heq : (1-t u/ρ)*ρ = ρ-t u := by field_simp
      rwa [heq]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hθunit ⟨u,hu⟩).1]
    calc
      _ ≤ (dist u v/ρ)*B := mul_le_mul ha (hfB _) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        have h := mul_nonneg L.coe_nonneg (dist_nonneg : 0≤dist u v)
        calc
          dist u v/ρ*B = (B/ρ)*dist u v := by ring
          _ ≤ _ := by rw [add_mul]; linarith
  by_cases hx : t x ≤ ρ <;> by_cases hy : t y ≤ ρ
  · rw [tubeCutoff,dif_pos hx,tubeCutoff,dif_pos hy]
    have hh := cutoff_product_dist_le θ f K L B hθ hfL hθunit hfB ⟨x,hx⟩ ⟨y,hy⟩
    change dist ((1-t x/ρ) • f ⟨x,hx⟩) ((1-t y/ρ) • f ⟨y,hy⟩) ≤ (ρ⁻¹*B+(L:ℝ))*dist x y at hh
    convert hh using 1; ring
  · rw [tubeCutoff,dif_pos hx,tubeCutoff,dif_neg hy,dist_zero_right]
    exact hcross x y hx hy
  · rw [tubeCutoff,dif_neg hx,tubeCutoff,dif_pos hy,dist_zero_left,dist_comm x y]
    exact hcross y x hy hx
  · rw [tubeCutoff,dif_neg hx,tubeCutoff,dif_neg hy,dist_self]
    positivity

theorem tube_iff_infDist (e : G → E) (he : Isometry e) [CompactSpace G] [Nonempty G]
    (ρ : ℝ) (x : E) : x ∈ Tube e ρ ↔ infDist x (range e) ≤ ρ := by
  constructor
  · rintro ⟨b,hb⟩
    exact (infDist_le_dist_of_mem (mem_range_self b)).trans hb
  · intro hx
    have hcompact : IsCompact (range e) := isCompact_range he.continuous
    obtain ⟨y,⟨b,rfl⟩,hy⟩ := hcompact.exists_infDist_eq_dist (range_nonempty e) x
    exact ⟨b,by rwa [hy] at hx⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.tube_cutoff_lipschitz
#print axioms FarmerJohnson.CK.tube_iff_infDist
