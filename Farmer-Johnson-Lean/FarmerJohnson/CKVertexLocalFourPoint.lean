import FarmerJohnson.CKShortPathFourPoint

/-! The weighted vertex metric is four-point on balls small relative to
the minimum edge weight times the combinatorial girth. -/
namespace FarmerJohnson.CK
noncomputable section
open scoped ENat
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
variable (w : V → V → ℝ) (m : ℝ) (hm : 0 < m)
    (hw : ∀ a b, G.Adj a b → m ≤ w a b) (hs : ∀ a b, w a b = w b a)
variable (hc : G.Preconnected)
include hm hw hs hc

theorem weightedDist_vertex_ball_fourPoint (N : ℕ) (A : ℝ)
    (hN : 12*A < (N:ℝ)*m) (hg : (N:ℕ∞) ≤ G.egirth)
    (b o x y z : V)
    (ho : weightedDist (G:=G) w o b ≤ A)
    (hx : weightedDist (G:=G) w x b ≤ A)
    (hy : weightedDist (G:=G) w y b ≤ A)
    (hz : weightedDist (G:=G) w z b ≤ A) :
    weightedDist (G:=G) w o y + weightedDist (G:=G) w x z ≤
      max (weightedDist (G:=G) w o x + weightedDist (G:=G) w y z)
          (weightedDist (G:=G) w o z + weightedDist (G:=G) w x y) := by
  have hdist (u v : V) (hu : weightedDist (G:=G) w u b ≤ A)
      (hv : weightedDist (G:=G) w v b ≤ A) :
      weightedDist (G:=G) w u v ≤ 2*A := by
    linarith [weightedDist_triangle w m hm hw hc u b v,weightedDist_comm (G:=G) w hs b v]
  obtain ⟨p,hp⟩ := exists_weightedDist_walk w m hm hw hc o x
  obtain ⟨q,hq⟩ := exists_weightedDist_walk w m hm hw hc o y
  obtain ⟨r,hr⟩ := exists_weightedDist_walk w m hm hw hc o z
  obtain ⟨xy,hxy⟩ := exists_weightedDist_walk w m hm hw hc x y
  obtain ⟨yz,hyz⟩ := exists_weightedDist_walk w m hm hw hc y z
  obtain ⟨xz,hxz⟩ := exists_weightedDist_walk w m hm hw hc x z
  have hlen : ((p.length + q.length + r.length + xy.length + yz.length + xz.length:ℕ):ℝ)*m < (N:ℝ)*m := by
    push_cast
    linarith [walkWeight_lower w m hw p,walkWeight_lower w m hw q,
      walkWeight_lower w m hw r,walkWeight_lower w m hw xy,walkWeight_lower w m hw yz,
      walkWeight_lower w m hw xz,hdist o x ho hx,hdist o y ho hy,hdist o z ho hz,
      hdist x y hx hy,hdist y z hy hz,hdist x z hx hz]
  have hn : p.length+q.length+r.length+xy.length+yz.length+xz.length < N := by
    exact_mod_cast (lt_of_mul_lt_mul_right hlen hm.le)
  have hg' : ((p.length+q.length+r.length+xy.length+yz.length+xz.length:ℕ):ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast hn) hg
  have h := short_paths_fourPoint w m hm hw hs p q r xy yz xz
    (isPath_of_weightedDist_walk w m hm hw p hp)
    (isPath_of_weightedDist_walk w m hm hw q hq)
    (isPath_of_weightedDist_walk w m hm hw r hr)
    (isPath_of_weightedDist_walk w m hm hw xy hxy)
    (isPath_of_weightedDist_walk w m hm hw yz hyz)
    (isPath_of_weightedDist_walk w m hm hw xz hxz) hg'
  simpa only [hp,hq,hr,hxy,hyz,hxz] using h

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.weightedDist_vertex_ball_fourPoint
