import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-! Tube retraction isolated from the large-girth local ball-Helly property. -/
namespace FarmerJohnson.CK
open Set
noncomputable section
variable {E G : Type*} [MetricSpace E] [MetricSpace G]

def Tube (e : G → E) (ρ : ℝ) : Set E :=
  {u | ∃ b : G, dist u (e b) ≤ ρ}

def LocalBallHelly (a : ℝ) (G : Type*) [MetricSpace G] : Prop :=
  ∀ (b : G) (P : Set (G × ℝ)),
    (∀ p ∈ P, dist p.1 b ≤ a ∧ 0 ≤ p.2) →
    (∀ p ∈ P, ∀ q ∈ P, dist p.1 q.1 ≤ p.2+q.2) →
    ∃ z : G, ∀ p ∈ P, dist z p.1 ≤ p.2

def TubePartial (e : G → E) (ρ L : ℝ) (S : Set (E × G)) : Prop :=
  (∀ g : G, (e g,g) ∈ S) ∧
  (∀ p ∈ S, p.1 ∈ Tube e ρ) ∧
  (∀ p ∈ S, ∀ q ∈ S, dist p.2 q.2 ≤ L*dist p.1 q.1)

theorem tube_partial_chain (e : G → E) (ρ L : ℝ) (c : Set (Set (E × G)))
    (hc : ∀ S ∈ c, TubePartial e ρ L S)
    (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    TubePartial e ρ L (⋃₀ c) := by
  obtain ⟨A,hA⟩ := hne
  refine ⟨?_,?_,?_⟩
  · intro g
    exact mem_sUnion.mpr ⟨A,hA,(hc A hA).1 g⟩
  · intro p hp
    obtain ⟨B,hB,hpB⟩ := mem_sUnion.mp hp
    exact (hc B hB).2.1 p hpB
  · intro p hp q hq
    obtain ⟨B,hB,hpB⟩ := mem_sUnion.mp hp
    obtain ⟨C,hC,hqC⟩ := mem_sUnion.mp hq
    rcases hchain.total hB hC with hBC|hCB
    · exact (hc C hC).2.2 p (hBC hpB) q hqC
    · exact (hc B hB).2.2 p hpB q (hCB hqC)

theorem tube_partial_one_point (e : G → E) (he : Isometry e)
    (ρ L : ℝ) (hρ : 0 ≤ ρ) (hL : 1 < L)
    (hball : LocalBallHelly (L*(2*(L+1)/(L-1)+1)*ρ) G)
    (S : Set (E × G)) (hS : TubePartial e ρ L S)
    (u : E) (hu : u ∈ Tube e ρ) :
    ∃ z : G, TubePartial e ρ L (insert (u,z) S) := by
  let M := 2*(L+1)/(L-1)
  have hL0 : 0 ≤ L := by linarith
  have hM : 1 ≤ M := by
    dsimp [M]
    apply (le_div_iff₀ (by linarith : 0<L-1)).2
    linarith
  obtain ⟨b,hb⟩ := hu
  let P : Set (G × ℝ) := {p | ∃ v ∈ S, dist u v.1 ≤ M*ρ ∧ p=(v.2,L*dist u v.1)}
  have hnear : ∀ p ∈ P, dist p.1 b ≤ L*(M+1)*ρ ∧ 0 ≤ p.2 := by
    rintro p ⟨v,hv,hnear,rfl⟩
    refine ⟨?_, mul_nonneg hL0 dist_nonneg⟩
    have h := hS.2.2 v hv (e b,b) (hS.1 b)
    have hvb : dist v.1 (e b) ≤ M*ρ+ρ := by
      have ht := dist_triangle v.1 u (e b)
      rw [dist_comm v.1 u] at ht
      linarith
    calc
      _ ≤ L*dist v.1 (e b) := h
      _ ≤ L*(M*ρ+ρ) := mul_le_mul_of_nonneg_left hvb hL0
      _ = _ := by ring
  have hpair : ∀ p ∈ P, ∀ q ∈ P, dist p.1 q.1 ≤ p.2+q.2 := by
    rintro p ⟨v,hv,_,rfl⟩ q ⟨w,hw,_,rfl⟩
    have ht := dist_triangle v.1 u w.1
    rw [dist_comm v.1 u] at ht
    calc
      _ ≤ L*dist v.1 w.1 := hS.2.2 v hv w hw
      _ ≤ L*(dist u v.1+dist u w.1) := mul_le_mul_of_nonneg_left ht hL0
      _ = _ := by ring
  obtain ⟨z,hz⟩ := hball b P hnear hpair
  have hbP : (b,L*dist u (e b)) ∈ P := by
    refine ⟨(e b,b),hS.1 b,?_,rfl⟩
    change dist u (e b) ≤ M*ρ
    exact hb.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hρ])
  have hzb : dist z b ≤ L*ρ := (hz _ hbP).trans (mul_le_mul_of_nonneg_left hb hL0)
  have hall : ∀ v ∈ S, dist z v.2 ≤ L*dist u v.1 := by
    intro v hv
    by_cases hvn : dist u v.1 ≤ M*ρ
    · exact hz _ ⟨v,hv,hvn,rfl⟩
    · obtain ⟨c,hc⟩ := hS.2.1 v hv
      have hvc : dist v.2 c ≤ L*ρ :=
        (hS.2.2 v hv (e c,c) (hS.1 c)).trans (mul_le_mul_of_nonneg_left hc hL0)
      have hbc : dist b c ≤ dist u v.1+2*ρ := by
        rw [← he.dist_eq b c]
        have h1 := dist_triangle (e b) u (e c)
        have h2 := dist_triangle u v.1 (e c)
        rw [dist_comm (e b) u] at h1
        linarith
      have hf : 2*(L+1)*ρ ≤ (L-1)*dist u v.1 := by
        have hlt := le_of_lt (lt_of_not_ge hvn)
        have ht := mul_le_mul_of_nonneg_left hlt (by linarith : 0≤L-1)
        have heq : (L-1)*(M*ρ)=2*(L+1)*ρ := by
          dsimp [M]
          field_simp [show L - 1 ≠ 0 by linarith]
        rw [heq] at ht
        exact ht
      have ht1 := dist_triangle z b v.2
      have ht2 := dist_triangle b c v.2
      rw [dist_comm c v.2] at ht2
      nlinarith
  refine ⟨z,?_,?_,?_⟩
  · intro g
    exact mem_insert_of_mem (u,z) (hS.1 g)
  · intro p hp
    rcases mem_insert_iff.mp hp with rfl|hp
    · exact ⟨b,hb⟩
    · exact hS.2.1 p hp
  · intro p hp q hq
    rcases mem_insert_iff.mp hp with rfl|hp <;> rcases mem_insert_iff.mp hq with rfl|hq
    · simp
    · exact hall q hq
    · rw [dist_comm p.2,dist_comm p.1]
      exact hall p hp
    · exact hS.2.2 p hp q hq

theorem tube_retraction_of_localHelly (e : G → E) (he : Isometry e)
    (ρ L : ℝ) (hρ : 0 ≤ ρ) (hL : 1 < L)
    (hball : LocalBallHelly (L*(2*(L+1)/(L-1)+1)*ρ) G) :
    ∃ r : Tube e ρ → G,
      (∀ g : G, r ⟨e g,⟨g,by simpa using hρ⟩⟩ = g) ∧
      ∀ u v, dist (r u) (r v) ≤ L*dist u v := by
  classical
  let init : Set (E × G) := Set.range (fun g : G => (e g,g))
  have hi : TubePartial e ρ L init := by
    refine ⟨fun g=>⟨g,rfl⟩,?_,?_⟩
    · rintro _ ⟨g,rfl⟩
      exact ⟨g,by simpa using hρ⟩
    · rintro _ ⟨g,rfl⟩ _ ⟨k,rfl⟩
      rw [he.dist_eq]
      exact le_mul_of_one_le_left dist_nonneg hL.le
  let good : Set (Set (E × G)) := {S | TubePartial e ρ L S}
  obtain ⟨S,_,hmax⟩ := zorn_subset_nonempty good (fun c hc hchain hne =>
    ⟨⋃₀ c,tube_partial_chain e ρ L c (fun A hA => hc hA) hchain hne,fun _ hA => subset_sUnion_of_mem hA⟩) init hi
  have hS : TubePartial e ρ L S := hmax.prop
  have htotal (u : Tube e ρ) : ∃ z : G, (u.val,z) ∈ S := by
    obtain ⟨z,hz⟩ := tube_partial_one_point e he ρ L hρ hL hball S hS u.val u.property
    have hle : S ⊆ insert (u.val,z) S := fun _ hm => mem_insert_of_mem (u.val,z) hm
    have hback := hmax.le_of_ge hz hle
    exact ⟨z,hback (mem_insert _ _)⟩
  let r (u : Tube e ρ) := Classical.choose (htotal u)
  have hr (u : Tube e ρ) : (u.val,r u) ∈ S := Classical.choose_spec (htotal u)
  refine ⟨r,?_,?_⟩
  · intro g
    have h := hS.2.2 _ (hr ⟨e g,⟨g,by simpa using hρ⟩⟩) (e g,g) (hS.1 g)
    simp only [Prod.fst,Prod.snd,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  · intro u v
    exact hS.2.2 _ (hr u) _ (hr v)
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.tube_partial_chain
#print axioms FarmerJohnson.CK.tube_partial_one_point
#print axioms FarmerJohnson.CK.tube_retraction_of_localHelly
