import FarmerJohnson.CKTubeCutoff
import FarmerJohnson.CKLocalTree

/-! The global graph extension, from compact local tree balls and bounded
contractive Banach-valued maps, with the exact cutoff Lipschitz budget. -/
namespace FarmerJohnson.CK
open Set Metric
noncomputable section
variable {E G X : Type*} [MetricSpace E] [MetricSpace G] [CompactSpace G] [Nonempty G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem graph_global_extension_of_localTrees (e : G → E) (he : Isometry e)
    (ρ B : ℝ) (hρ : 0<ρ) (hB : 0≤B) (L : NNReal) (hL : 1<(L:ℝ))
    (T : ∀ g : G, MetricTreeAxioms (closedBall g ((L:ℝ)*(2*((L:ℝ)+1)/((L:ℝ)-1)+1)*ρ)))
    (b : G → X) (hb : LipschitzWith 1 b) (hbB : ∀ g, ‖b g‖≤B) :
    ∃ F : E → X, (∀ g, F (e g)=b g) ∧
      (∀ x y, dist (F x) (F y) ≤ ((L:ℝ)+B/ρ)*dist x y) := by
  let a := (L:ℝ)*(2*((L:ℝ)+1)/((L:ℝ)-1)+1)*ρ
  have ha : 0≤a := by
    dsimp [a]
    have hpos : 0<(L:ℝ)-1 := by linarith
    positivity
  have hball : LocalBallHelly a G := local_ball_helly_of_tree_balls a ha T
  obtain ⟨r,hr,hLip⟩ := tube_retraction_of_localHelly e he ρ L hρ.le hL hball
  let t (x : E) := infDist x (range e)
  let q (x : {x // t x ≤ ρ}) : Tube e ρ :=
    ⟨x.val,(tube_iff_infDist e he ρ x.val).mpr x.property⟩
  let f (x : {x // t x ≤ ρ}) := b (r (q x))
  have hfLip : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h1 := hb.dist_le_mul (r (q x)) (r (q y))
    simp only [NNReal.coe_one,one_mul] at h1
    exact h1.trans (hLip (q x) (q y))
  let F := tubeCutoff t ρ f
  refine ⟨F,?_,tube_cutoff_lipschitz t ρ B hρ (fun _=>infDist_nonneg) (lipschitz_infDist_pt (range e)) hB L f (fun x=>hbB _) hfLip⟩
  intro g
  have ht : t (e g)=0 := by
    change infDist (e g) (range e) = 0
    exact le_antisymm (by simpa using infDist_le_dist_of_mem (x:=e g) (s:=range e) (mem_range_self g)) infDist_nonneg
  have htg : t (e g) ≤ ρ := by rw [ht]; exact hρ.le
  change tubeCutoff t ρ f (e g)=b g
  rw [tubeCutoff,dif_pos htg]
  simp only [ht,zero_div,sub_zero,one_smul,f]
  exact congrArg b (hr g)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.graph_global_extension_of_localTrees
