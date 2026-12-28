import FarmerJohnson.CKEdgeRealization
import FarmerJohnson.CKWeightedGeodesic

/-! Splitting of genuine paths at an arbitrary prescribed length. -/
namespace FarmerJohnson.CK.EdgePoint
noncomputable section
variable {V E : Type*} {len : E → ℝ} [MetricSpace V]
variable (a b : E → V)

def Splittable (x y : EdgePoint V E len) (L : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ L → ∃ z : EdgePoint V E len,
    metricDist a b x z ≤ t ∧ metricDist a b z y ≤ L - t

theorem splittable_reverse {x y : EdgePoint V E len} {L : ℝ}
    (h : Splittable a b x y L) : Splittable a b y x L := by
  intro t ht htL
  obtain ⟨z,hz,hz'⟩ := h (L-t) (sub_nonneg.mpr htL) (by linarith)
  exact ⟨z,by rw [metricDist_comm]; linarith,by rw [metricDist_comm]; linarith⟩

theorem splittable_zero (x : EdgePoint V E len) : Splittable a b x x 0 := by
  intro t ht htL
  exact ⟨x,by rw [metricDist_self]; linarith,by rw [metricDist_self]; linarith⟩

variable (he : ∀ e, dist (a e) (b e) ≤ len e)
include he

theorem splittable_append {x y z : EdgePoint V E len} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (h : Splittable a b x y L) (k : Splittable a b y z M) :
    Splittable a b x z (L+M) := by
  have hx : metricDist a b x y ≤ L := by
    obtain ⟨v,hv,hv'⟩ := h 0 le_rfl hL
    linarith [metricDist_triangle a b he x v y]
  have hy : metricDist a b y z ≤ M := by
    obtain ⟨v,hv,hv'⟩ := k 0 le_rfl hM
    linarith [metricDist_triangle a b he y v z]
  intro t ht htL
  by_cases htl : t ≤ L
  · obtain ⟨v,hv,hv'⟩ := h t ht htl
    exact ⟨v,hv,by linarith [metricDist_triangle a b he v y z]⟩
  · obtain ⟨v,hv,hv'⟩ := k (t-L) (by linarith) (by linarith)
    exact ⟨v,by linarith [metricDist_triangle a b he x y v],by linarith⟩

theorem splittable_chart (e : E) (hl : 0 < len e) (s t : Set.Icc (0:ℝ) (len e)) :
    Splittable a b (edgeChart a b e s) (edgeChart a b e t) |s.val-t.val| := by
  have h (s t : Set.Icc (0:ℝ) (len e)) (hst : s.val ≤ t.val) :
      Splittable a b (edgeChart a b e s) (edgeChart a b e t) |s.val-t.val| := by
    intro u hu hult
    rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hult
    let v : Set.Icc (0:ℝ) (len e) := ⟨s.val+u,by linarith [s.property.1],by linarith [t.property.2]⟩
    refine ⟨edgeChart a b e v,?_,?_⟩
    · obtain ⟨r,hr⟩ := edgeChart_route a b e hl (he e) s v
      apply (metricDist_le_cost a b r).trans
      apply hr.trans
      change |s.val-(s.val+u)| ≤ u
      rw [abs_of_nonpos (by linarith)]
      linarith
    · obtain ⟨r,hr⟩ := edgeChart_route a b e hl (he e) v t
      apply (metricDist_le_cost a b r).trans
      apply hr.trans
      change |s.val+u-t.val| ≤ |s.val-t.val|-u
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (sub_nonpos.mpr hst)]
      linarith
  by_cases hst : s.val ≤ t.val
  · exact h s t hst
  · rw [abs_sub_comm]
    exact splittable_reverse a b (h t s (le_of_not_ge hst))

theorem splittable_access (x : EdgePoint V E len) (i : Bool) :
    Splittable a b x (.vertex (port a b x i)) (access x i) := by
  cases x with
  | vertex v => exact splittable_zero a b (.vertex v)
  | interior e r hr hrl =>
    let s : Set.Icc (0:ℝ) (len e) := ⟨r,hr.le,hrl.le⟩
    have hl : 0 < len e := hr.trans hrl
    have hs := edgeChart_interior a b e s hr hrl
    cases i
    · let t : Set.Icc (0:ℝ) (len e) := ⟨0,le_rfl,hl.le⟩
      have ht := edgeChart_zero a b e t rfl
      have h := splittable_chart a b he e hl s t
      rw [hs,ht] at h
      simpa [s,t,port,access,abs_of_pos hr] using h
    · let t : Set.Icc (0:ℝ) (len e) := ⟨len e,hl.le,le_rfl⟩
      have ht := edgeChart_length a b e t hl rfl
      have h := splittable_chart a b he e hl s t
      rw [hs,ht] at h
      simpa [s,t,port,access,abs_of_neg (sub_neg.mpr hrl)] using h

theorem splittable_edge (e : E) (hl : 0 < len e) :
    Splittable (len:=len) a b (.vertex (a e)) (.vertex (b e)) (len e) := by
  let s : Set.Icc (0:ℝ) (len e) := ⟨0,le_rfl,hl.le⟩
  let t : Set.Icc (0:ℝ) (len e) := ⟨len e,hl.le,le_rfl⟩
  have h := splittable_chart a b he e hl s t
  rw [edgeChart_zero a b e s rfl,edgeChart_length a b e t hl rfl] at h
  simpa [s,t,abs_of_pos hl] using h

theorem splittable_route
    (hv : ∀ u v : V, Splittable (len:=len) a b (.vertex u) (.vertex v) (dist u v))
    {x y : EdgePoint V E len} (r : Route x y) :
    Splittable a b x y (r.cost a b) := by
  cases r with
  | via i j =>
    exact splittable_append a b he
      (add_nonneg (access_nonneg x i) dist_nonneg) (access_nonneg y j)
      (splittable_append a b he (access_nonneg x i) dist_nonneg
        (splittable_access a b he x i) (hv _ _))
      (splittable_reverse a b (splittable_access a b he y j))
  | direct e r t hr hrl ht htl =>
    let s : Set.Icc (0:ℝ) (len e) := ⟨r,hr.le,hrl.le⟩
    let u : Set.Icc (0:ℝ) (len e) := ⟨t,ht.le,htl.le⟩
    have h := splittable_chart a b he e (hr.trans hrl) s u
    rw [edgeChart_interior a b e s hr hrl,edgeChart_interior a b e u ht htl] at h
    exact h

theorem exists_geodesic_split
    (hv : ∀ u v : V, Splittable (len:=len) a b (.vertex u) (.vertex v) (dist u v))
    (x y : EdgePoint V E len) (t : ℝ) (ht : 0 ≤ t) (htL : t ≤ metricDist a b x y) :
    ∃ z, metricDist a b x z = t ∧ metricDist a b z y = metricDist a b x y - t := by
  obtain ⟨r,hr⟩ := exists_route_eq a b x y
  obtain ⟨z,hz,hz'⟩ := splittable_route a b he hv r t ht (by rwa [hr])
  rw [hr] at hz'
  have h := metricDist_triangle a b he x z y
  exact ⟨z,by linarith,by linarith⟩

end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.splittable_reverse
#print axioms FarmerJohnson.CK.EdgePoint.splittable_zero
#print axioms FarmerJohnson.CK.EdgePoint.splittable_append
#print axioms FarmerJohnson.CK.EdgePoint.splittable_chart
#print axioms FarmerJohnson.CK.EdgePoint.splittable_access
#print axioms FarmerJohnson.CK.EdgePoint.splittable_edge
#print axioms FarmerJohnson.CK.EdgePoint.splittable_route
#print axioms FarmerJohnson.CK.EdgePoint.exists_geodesic_split
