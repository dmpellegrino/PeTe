import FarmerJohnson.K33Definitions

/-! The actual lifted scalar tests on a metric domain separated by
the six fibers of K(3,3). The ramps use metric distance to the
anchor fiber, with value ε when that fiber is empty. No finiteness of
the original domain or attainment of set distances is required. -/

namespace FarmerJohnson.K33Lift
open FarmerJohnson
variable {α : Type*} [PseudoMetricSpace α]

def side (i : Fin 6) : ℕ := i.val / 3

def Separated (S : α → Fin 6) : Prop :=
  ∀ x y, (graphDist (S x) (S y):ℝ) ≤ dist x y

def fiber (S : α → Fin 6) (s : Fin 6) : Set α := {x | S x = s}

noncomputable def ramp (S : α → Fin 6) (ε : ℝ) (s : Fin 6) (x : α) : ℝ := by
  classical
  exact if (fiber S s).Nonempty then min ε (max 0 (Metric.infDist x (fiber S s)-1)) else ε

theorem ramp_nonneg (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε) (s : Fin 6) (x : α) :
    0 ≤ ramp S ε s x := by
  classical
  unfold ramp
  split
  · exact le_min hε (le_max_left _ _)
  · exact hε

theorem ramp_le_eps (S : α → Fin 6) (ε : ℝ) (s : Fin 6) (x : α) :
    ramp S ε s x ≤ ε := by
  classical
  unfold ramp
  split
  · exact min_le_left _ _
  · rfl

/-- All ramps are 1-Lipschitz, also for empty fibers. -/
theorem ramp_abs_sub_le (S : α → Fin 6) (ε : ℝ) (s : Fin 6) (x y : α) :
    |ramp S ε s x-ramp S ε s y| ≤ dist x y := by
  classical
  unfold ramp
  by_cases hs : (fiber S s).Nonempty
  · simp only [if_pos hs]
    have hInf : |Metric.infDist x (fiber S s)-Metric.infDist y (fiber S s)| ≤ dist x y := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        (Metric.lipschitz_infDist_pt (fiber S s)).dist_le_mul x y
    let a := Metric.infDist x (fiber S s)-1
    let b := Metric.infDist y (fiber S s)-1
    calc
      |min ε (max 0 a)-min ε (max 0 b)| ≤ |max 0 a-max 0 b| := by
        have h := abs_min_sub_min_le_max ε (max 0 a) ε (max 0 b)
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 a-max 0 b))] at h
        exact h
      _ ≤ |a-b| := by
        simpa only [max_comm 0 a, max_comm 0 b] using abs_max_sub_max_le_abs a b 0
      _ ≤ dist x y := by
        dsimp [a,b]
        rw [show Metric.infDist x (fiber S s)-1-(Metric.infDist y (fiber S s)-1) =
          Metric.infDist x (fiber S s)-Metric.infDist y (fiber S s) by ring]
        exact hInf
  · simp only [if_neg hs, sub_self, abs_zero]
    exact dist_nonneg

theorem ramp_lipschitz (S : α → Fin 6) (ε : ℝ) (s : Fin 6) :
    LipschitzWith 1 (ramp S ε s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using ramp_abs_sub_le S ε s x y

/-- Distance from any known point in the fiber bounds the ramp. -/
theorem ramp_le_dist_sub_one (S : α → Fin 6) (ε : ℝ) (s : Fin 6) (x y : α)
    (hx : S x = s) (hxy : 1 ≤ dist y x) : ramp S ε s y ≤ dist y x-1 := by
  classical
  have hmem : x ∈ fiber S s := hx
  have hne : (fiber S s).Nonempty := ⟨x, hmem⟩
  unfold ramp
  rw [if_pos hne]
  apply (min_le_right _ _).trans
  apply max_le (by linarith)
  linarith [Metric.infDist_le_dist_of_mem (x := y) hmem]

/-- If the fiber misses the open ball of radius 1+ε, the ramp saturates.
This includes an empty fiber, with no attainment assumption. -/
theorem ramp_eq_eps (S : α → Fin 6) (ε : ℝ) (s : Fin 6) (y : α)
    (hfar : ∀ x, S x = s → 1+ε ≤ dist y x) : ramp S ε s y = ε := by
  classical
  unfold ramp
  by_cases hs : (fiber S s).Nonempty
  · rw [if_pos hs]
    apply min_eq_left
    have hd : 1+ε ≤ Metric.infDist y (fiber S s) :=
      (Metric.le_infDist hs).mpr (fun {x} hx => hfar x hx)
    exact (show ε ≤ Metric.infDist y (fiber S s)-1 by linarith).trans (le_max_right _ _)
  · rw [if_neg hs]

theorem graphDist_cross {i j : Fin 6} (h : side i ≠ side j) : graphDist i j = 1 := by
  have hn : i ≠ j := fun he => h (congrArg side he)
  change i.val/3 ≠ j.val/3 at h
  unfold graphDist
  rw [if_neg hn, if_neg h]

theorem graphDist_same {i j : Fin 6} (h : side i = side j) (hne : i ≠ j) : graphDist i j = 2 := by
  change i.val/3 = j.val/3 at h
  unfold graphDist
  rw [if_neg hne, if_pos h]

theorem dist_cross_ge_one (S : α → Fin 6) (hS : Separated S) {x y : α}
    (h : side (S x) ≠ side (S y)) : 1 ≤ dist x y := by
  simpa only [graphDist_cross h, Nat.cast_one] using hS x y

theorem dist_same_ge_two (S : α → Fin 6) (hS : Separated S) {x y : α}
    (h : side (S x) = side (S y)) (hne : S x ≠ S y) : 2 ≤ dist x y := by
  simpa only [graphDist_same h hne, Nat.cast_ofNat] using hS x y

theorem dist_distinct_ge_one (S : α → Fin 6) (hS : Separated S) {x y : α}
    (hne : S x ≠ S y) : 1 ≤ dist x y := by
  by_cases h : side (S x) = side (S y)
  · exact (by norm_num : (1:ℝ) ≤ 2).trans (dist_same_ge_two S hS h hne)
  · exact dist_cross_ge_one S hS h

/-- A bit chooses whether the ramp contributes on its labeled fiber. -/
noncomputable def bitRamp (S : α → Fin 6) (ε : ℝ) (s : Fin 6)
    (b : Fin 6 → Bool) (x : α) : ℝ :=
  if b (S x) then ramp S ε s x else 0

theorem bitRamp_nonneg (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε)
    (s : Fin 6) (b : Fin 6 → Bool) (x : α) : 0 ≤ bitRamp S ε s b x := by
  unfold bitRamp
  split
  · exact ramp_nonneg S ε hε s x
  · rfl

theorem bitRamp_le_eps (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε)
    (s : Fin 6) (b : Fin 6 → Bool) (x : α) : bitRamp S ε s b x ≤ ε := by
  unfold bitRamp
  split
  · exact ramp_le_eps S ε s x
  · exact hε

theorem bitRamp_le_dist_sub_one (S : α → Fin 6) (ε : ℝ) (s : Fin 6)
    (b : Fin 6 → Bool) (x y : α) (hx : S x = s) (hxy : 1 ≤ dist y x) :
    bitRamp S ε s b y ≤ dist y x-1 := by
  unfold bitRamp
  split
  · exact ramp_le_dist_sub_one S ε s x y hx hxy
  · linarith

theorem bitRamp_abs_sub_le_same (S : α → Fin 6) (ε : ℝ) (s : Fin 6)
    (b : Fin 6 → Bool) (x y : α) (h : S x = S y) :
    |bitRamp S ε s b x-bitRamp S ε s b y| ≤ dist x y := by
  unfold bitRamp
  rw [h]
  cases hb : b (S y)
  · simpa only [Bool.false_eq_true, if_false, sub_self, abs_zero] using
      (dist_nonneg : 0 ≤ dist x y)
  · simpa [hb] using ramp_abs_sub_le S ε s x y

theorem bitRamp_abs_sub_le_eps (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε)
    (s : Fin 6) (b : Fin 6 → Bool) (x y : α) :
    |bitRamp S ε s b x-bitRamp S ε s b y| ≤ ε := by
  have hx0 := bitRamp_nonneg S ε hε s b x
  have hy0 := bitRamp_nonneg S ε hε s b y
  have hx := bitRamp_le_eps S ε hε s b x
  have hy := bitRamp_le_eps S ε hε s b y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The lifted scalar contraction. On the distinguished side its values
are -1 at the anchor and +1 at the companions; on the opposite side
they are the nonnegative bit ramps. -/
noncomputable def liftedTest (S : α → Fin 6) (ε : ℝ) (s : Fin 6)
    (b : Fin 6 → Bool) (x : α) : ℝ :=
  if S x = s then -1 else if side (S x) = side s then 1 else bitRamp S ε s b x

theorem lifted_anchor (S : α → Fin 6) (ε : ℝ) (s : Fin 6)
    (b : Fin 6 → Bool) (x : α) (h : S x = s) :
    liftedTest S ε s b x = -1 := by simp [liftedTest, h]

theorem lifted_companion (S : α → Fin 6) (ε : ℝ) (s : Fin 6)
    (b : Fin 6 → Bool) (x : α) (hside : side (S x) = side s) (hne : S x ≠ s) :
    liftedTest S ε s b x = 1 := by simp [liftedTest, hside, hne]

theorem lifted_opposite (S : α → Fin 6) (ε : ℝ) (s : Fin 6)
    (b : Fin 6 → Bool) (x : α) (hside : side (S x) ≠ side s) :
    liftedTest S ε s b x = bitRamp S ε s b x := by
  have hne : S x ≠ s := fun h => hside (congrArg side h)
  simp [liftedTest, hside, hne]

theorem anchor_cross_exact (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε) (s : Fin 6)
    (b : Fin 6 → Bool) (x y : α) (hx : S x = s) (hy : side (S y) ≠ side s) :
    |liftedTest S ε s b x-liftedTest S ε s b y| = 1+bitRamp S ε s b y := by
  rw [lifted_anchor S ε s b x hx, lifted_opposite S ε s b y hy]
  rw [abs_of_nonpos (by linarith [bitRamp_nonneg S ε hε s b y])]
  ring

theorem companion_cross_exact (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : Fin 6) (b : Fin 6 → Bool) (x y : α)
    (hx : side (S x) = side s) (hne : S x ≠ s) (hy : side (S y) ≠ side s) :
    |liftedTest S ε s b x-liftedTest S ε s b y| = 1-bitRamp S ε s b y := by
  rw [lifted_companion S ε s b x hx hne, lifted_opposite S ε s b y hy]
  exact abs_of_nonneg (by linarith [bitRamp_le_eps S ε hε s b y])

/-- Cross-edge distances never decrease below 1-ε. -/
theorem cross_difference_ge_one_sub (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : Fin 6) (b : Fin 6 → Bool) (x y : α)
    (hx : side (S x) = side s) (hy : side (S y) ≠ side s) :
    1-ε ≤ |liftedTest S ε s b x-liftedTest S ε s b y| := by
  by_cases ha : S x = s
  · rw [anchor_cross_exact S ε hε s b x y ha hy]
    linarith [bitRamp_nonneg S ε hε s b y]
  · rw [companion_cross_exact S ε hε hε1 s b x y hx ha hy]
    linarith [bitRamp_le_eps S ε hε s b y]

private theorem lifted_cross_upper (S : α → Fin 6) (hS : Separated S)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : Fin 6) (b : Fin 6 → Bool) (x y : α)
    (hx : side (S x) = side s) (hy : side (S y) ≠ side s) :
    |liftedTest S ε s b x-liftedTest S ε s b y| ≤ dist x y := by
  have hxy : 1 ≤ dist x y :=
    dist_cross_ge_one S hS (fun h => hy (h.symm.trans hx))
  by_cases ha : S x = s
  · rw [anchor_cross_exact S ε hε s b x y ha hy]
    have hr := bitRamp_le_dist_sub_one S ε s b x y ha (by rwa [dist_comm])
    rw [dist_comm] at hr
    linarith
  · rw [companion_cross_exact S ε hε hε1 s b x y hx ha hy]
    linarith [bitRamp_nonneg S ε hε s b y]

/-- Actual scalar contraction on the original metric domain. -/
theorem liftedTest_contraction (S : α → Fin 6) (hS : Separated S)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : Fin 6) (b : Fin 6 → Bool) (x y : α) :
    |liftedTest S ε s b x-liftedTest S ε s b y| ≤ dist x y := by
  by_cases hx : side (S x) = side s
  · by_cases hy : side (S y) = side s
    · by_cases hax : S x = s
      · by_cases hay : S y = s
        · rw [lifted_anchor S ε s b x hax, lifted_anchor S ε s b y hay]
          simpa only [sub_self, abs_zero] using (dist_nonneg : 0 ≤ dist x y)
        · rw [lifted_anchor S ε s b x hax, lifted_companion S ε s b y hy hay]
          have hd := dist_same_ge_two S hS (hx.trans hy.symm) (fun h => hay (h.symm.trans hax))
          norm_num
          exact hd
      · by_cases hay : S y = s
        · rw [lifted_companion S ε s b x hx hax, lifted_anchor S ε s b y hay]
          have hd := dist_same_ge_two S hS (hx.trans hy.symm) (fun h => hax (h.trans hay))
          norm_num
          exact hd
        · rw [lifted_companion S ε s b x hx hax, lifted_companion S ε s b y hy hay]
          simpa only [sub_self, abs_zero] using (dist_nonneg : 0 ≤ dist x y)
    · exact lifted_cross_upper S hS ε hε hε1 s b x y hx hy
  · by_cases hy : side (S y) = side s
    · rw [abs_sub_comm, dist_comm]
      exact lifted_cross_upper S hS ε hε hε1 s b y x hy hx
    · rw [lifted_opposite S ε s b x hx, lifted_opposite S ε s b y hy]
      by_cases h : S x = S y
      · exact bitRamp_abs_sub_le_same S ε s b x y h
      · exact (bitRamp_abs_sub_le_eps S ε hε s b x y).trans
          (hε1.trans (dist_distinct_ge_one S hS h))

theorem liftedTest_lipschitz (S : α → Fin 6) (hS : Separated S)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : Fin 6) (b : Fin 6 → Bool) : LipschitzWith 1 (liftedTest S ε s b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    liftedTest_contraction S hS ε hε hε1 s b x y

/-- A true bit on a saturated opposite fiber realizes the exact
anchor increment ε. -/
theorem anchor_cross_increment (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε)
    (s : Fin 6) (b : Fin 6 → Bool) (x y : α) (hx : S x = s)
    (hy : side (S y) ≠ side s) (hb : b (S y) = true)
    (hfar : ∀ z, S z = s → 1+ε ≤ dist y z) :
    |liftedTest S ε s b x-liftedTest S ε s b y| = 1+ε := by
  rw [anchor_cross_exact S ε hε s b x y hx hy]
  simp [bitRamp, hb, ramp_eq_eps S ε s y hfar]

/-- A false bit leaves a cross-edge distance at one. -/
theorem cross_false_bit (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : Fin 6) (b : Fin 6 → Bool) (x y : α)
    (hx : side (S x) = side s) (hy : side (S y) ≠ side s) (hb : b (S y) = false) :
    |liftedTest S ε s b x-liftedTest S ε s b y| = 1 := by
  by_cases ha : S x = s
  · simp [anchor_cross_exact S ε hε s b x y ha hy, bitRamp, hb]
  · simp [companion_cross_exact S ε hε hε1 s b x y hx ha hy, bitRamp, hb]

/-- A saturated opposite-side point and an opposite-side false bit
give an exact gain ε over the baseline zero difference. -/
theorem opposite_bit_event (S : α → Fin 6) (ε : ℝ) (hε : 0 ≤ ε) (s : Fin 6)
    (b : Fin 6 → Bool) (x y : α)
    (hx : side (S x) ≠ side s) (hy : side (S y) ≠ side s)
    (hbx : b (S x) = true) (hby : b (S y) = false)
    (hfar : ∀ z, S z = s → 1+ε ≤ dist x z) :
    |liftedTest S ε s b x-liftedTest S ε s b y| = ε := by
  rw [lifted_opposite S ε s b x hx, lifted_opposite S ε s b y hy]
  simp [bitRamp, hbx, hby, ramp_eq_eps S ε s x hfar, abs_of_nonneg hε]

end FarmerJohnson.K33Lift

#print axioms FarmerJohnson.K33Lift.ramp_nonneg
#print axioms FarmerJohnson.K33Lift.ramp_le_eps
#print axioms FarmerJohnson.K33Lift.ramp_abs_sub_le
#print axioms FarmerJohnson.K33Lift.ramp_lipschitz
#print axioms FarmerJohnson.K33Lift.ramp_le_dist_sub_one
#print axioms FarmerJohnson.K33Lift.ramp_eq_eps
#print axioms FarmerJohnson.K33Lift.dist_cross_ge_one
#print axioms FarmerJohnson.K33Lift.dist_same_ge_two
#print axioms FarmerJohnson.K33Lift.dist_distinct_ge_one
#print axioms FarmerJohnson.K33Lift.bitRamp_abs_sub_le_same
#print axioms FarmerJohnson.K33Lift.bitRamp_abs_sub_le_eps
#print axioms FarmerJohnson.K33Lift.anchor_cross_exact
#print axioms FarmerJohnson.K33Lift.companion_cross_exact
#print axioms FarmerJohnson.K33Lift.cross_difference_ge_one_sub
#print axioms FarmerJohnson.K33Lift.liftedTest_contraction
#print axioms FarmerJohnson.K33Lift.liftedTest_lipschitz
#print axioms FarmerJohnson.K33Lift.anchor_cross_increment
#print axioms FarmerJohnson.K33Lift.cross_false_bit

#print axioms FarmerJohnson.K33Lift.opposite_bit_event
