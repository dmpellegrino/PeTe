import FarmerJohnson.IntegralScaledUnion

open scoped BigOperators NNReal ENNReal
namespace FarmerJohnson.IntegralBlock
noncomputable section
universe u
variable {E V : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, NormedSpace ℝ (E j)] [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] {S : ℕ → Type*} {Ω : ℕ → Type u} [∀ j, Fintype (Ω j)]

/-- The extra origin label is equipped with a one-point probability space. -/
def wedgeΩ (Ω : ℕ → Type u) : Option ℕ → Type u
  | none => PUnit
  | some j => Ω j

instance wedgeΩFintype (j : Option ℕ) : Fintype (wedgeΩ (Ω:=Ω) j) := by
  cases j with
  | none => exact inferInstanceAs (Fintype PUnit)
  | some j => exact inferInstanceAs (Fintype (Ω j))

def wedgeMass (μ : ∀ j, Ω j → ℝ) (j : Option ℕ) : wedgeΩ (Ω:=Ω) j → ℝ :=
  match j with
  | none => fun _ => 1
  | some j => μ j

def wedgeLabel : Option (Σ j, S j) → Option ℕ
  | none => none
  | some p => some p.1

def wedgeTest (t : ℕ → ℝ) (g : ∀ j, Ω j → S j → ℝ) (j : Option ℕ)
    (a : wedgeΩ (Ω:=Ω) j) (p : Option (Σ i, S i)) : ℝ :=
  match j, a, p with
  | some j, a, some p => if h : p.1 = j then t j * g j a (h ▸ p.2) else 0
  | _, _, _ => 0

def wedgeRadius (t : ℕ → ℝ) (e : ∀ j, S j → E j) : Option (Σ j,S j) → ℝ
  | none => 0
  | some p => ‖t p.1 • e p.1 p.2‖

theorem wedgeImage_none_dist (t : ℕ → ℝ) (f : ∀ j, S j → V j) (a : Σ j,S j) :
    dist (wedgeImage t f none) (wedgeImage t f (some a)) = ‖t a.1 • f a.1 a.2‖ := by
  change dist 0 (lp.single 2 a.1 (t a.1 • f a.1 a.2)) = _
  rw [dist_zero_left,lp.norm_single (by norm_num : 0 < (2:ENNReal))]

theorem wedgeImage_same_dist (t : ℕ → ℝ) (f : ∀ j, S j → V j) (j : ℕ) (a b : S j) :
    dist (wedgeImage t f (some ⟨j,a⟩)) (wedgeImage t f (some ⟨j,b⟩)) =
      dist (t j • f j a) (t j • f j b) := by
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  exact (lp.isometry_single (E:=V) (p:=2) j).dist_eq _ _

theorem wedgeImage_cross_dist_le (t : ℕ → ℝ) (f : ∀ j, S j → V j) (i j : ℕ)
    (a : S i) (b : S j) :
    dist (wedgeImage t f (some ⟨i,a⟩)) (wedgeImage t f (some ⟨j,b⟩)) ≤
      ‖t i • f i a‖ + ‖t j • f j b‖ :=
  lpTwo_dist_single_le i j _ _

theorem wedgeMap_summing (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (e : ∀ j, S j → E j) (he : Function.Injective (wedgePoint t e))
    (f : ∀ j, S j → V j) (μ : ∀ j, Ω j → ℝ) (g : ∀ j, Ω j → S j → ℝ)
    (hμ : ∀ j ω, 0 ≤ μ j ω) (hprob : ∀ j, ∑ ω, μ j ω = 1)
    (hR : ∀ j ω a, |g j ω a| ≤ ‖e j a‖)
    (hs : ∀ j ω a b, |g j ω a-g j ω b| ≤ dist (e j a) (e j b))
    (hS : ∀ j a b, dist (f j a) (f j b) ≤ 4 * ∑ ω, μ j ω * |g j ω a-g j ω b|)
    (hC : ∀ j a, ‖f j a‖ ≤ 4 * ∑ ω, μ j ω * |g j ω a|) :
    Summing.piLExtended (wedgeMap t e f) 1 ≤ ENNReal.ofReal 16 := by
  classical
  letI : MetricSpace (Option (Σ j, S j)) := MetricSpace.induced (wedgePoint t e) he inferInstance
  have hdom : Summing.piLExtended (wedgeImage t f) 1 ≤ ENNReal.ofReal 16 := by
    refine arbitrary_wedge_summing (wedgeImage t f) wedgeLabel (wedgeTest t g)
      (wedgeRadius t e) (wedgeMass μ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j a
      cases j with
      | none => exact zero_le_one
      | some j => exact hμ j a
    · intro j
      cases j with
      | none => simp [wedgeMass,wedgeΩ]
      | some j => exact hprob j
    · intro x
      cases x with
      | none => intro a; simp [wedgeLabel,wedgeTest,wedgeRadius]
      | some p =>
        rcases p with ⟨j,b⟩
        intro a
        simp only [wedgeLabel,wedgeTest,wedgeRadius,dite_true,eq_mp_eq_cast,cast_eq,
          abs_mul,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hR j a b) (abs_nonneg _)
    · intro j a x y hx hy
      cases x with
      | none =>
        cases y with
        | none => simp [wedgeTest]
        | some q => simp [wedgeLabel] at hx hy; subst j; contradiction
      | some p =>
        cases y with
        | none => simp [wedgeLabel] at hx hy; subst j; contradiction
        | some q =>
          rcases p with ⟨i,b⟩
          rcases q with ⟨k,c⟩
          simp only [wedgeLabel] at hx hy
          subst j
          have hki : k=i := Option.some.inj hy
          subst k
          simp only [wedgeTest,dite_true,eq_mp_eq_cast,cast_eq,← mul_sub,abs_mul,abs_of_pos (ht i)]
          change _ ≤ dist (wedgePoint t e (some ⟨i,b⟩)) (wedgePoint t e (some ⟨i,c⟩))
          rw [wedgePoint_same_dist,dist_smul₀,Real.norm_of_nonneg (ht i).le]
          exact mul_le_mul_of_nonneg_left (hs i a b c) (ht i).le
    · intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact False.elim (hxy rfl)
        | some q =>
          change max 0 ‖t q.1 • e q.1 q.2‖ ≤ dist (wedgePoint t e none) (wedgePoint t e (some q))
          rw [wedgePoint_none_dist,max_eq_right (norm_nonneg _)]
      | some p =>
        cases y with
        | none =>
          change max ‖t p.1 • e p.1 p.2‖ 0 ≤ dist (wedgePoint t e (some p)) (wedgePoint t e none)
          rw [dist_comm,wedgePoint_none_dist,max_eq_left (norm_nonneg _)]
        | some q =>
          rcases p with ⟨i,b⟩; rcases q with ⟨j,c⟩
          have hij : i ≠ j := fun h => hxy (by simp [wedgeLabel,h])
          change _ ≤ dist (wedgePoint t e (some ⟨i,b⟩)) (wedgePoint t e (some ⟨j,c⟩))
          rw [wedgePoint_cross_dist t e i j hij]
          rfl
    · intro j x y hx hy
      cases x with
      | none =>
        cases y with
        | none => simp [wedgeTest,wedgeImage]
        | some q => simp [wedgeLabel] at hx hy; subst j; contradiction
      | some p =>
        cases y with
        | none => simp [wedgeLabel] at hx hy; subst j; contradiction
        | some q =>
          rcases p with ⟨i,b⟩
          rcases q with ⟨k,c⟩
          simp only [wedgeLabel] at hx hy
          subst j
          have hki : k=i := Option.some.inj hy
          subst k
          rw [wedgeImage_same_dist,dist_smul₀,Real.norm_of_nonneg (ht i).le]
          simp only [wedgeTest,dite_true,eq_mp_eq_cast,cast_eq,wedgeMass,← mul_sub,abs_mul,abs_of_pos (ht i)]
          simp_rw [mul_left_comm (μ i _) (t i),← Finset.mul_sum]
          simpa only [mul_left_comm (t i) 4] using mul_le_mul_of_nonneg_left (hS i b c) (ht i).le
    · intro x y hxy
      have hr (z : Option (Σ j, S j)) :
          ‖wedgeImage t f z‖ ≤ 4 * ∑ a, wedgeMass μ (wedgeLabel z) a * |wedgeTest t g (wedgeLabel z) a z| := by
        cases z with
        | none => simp [wedgeImage,wedgeLabel,wedgeTest,wedgeMass]
        | some p =>
          rcases p with ⟨j,c⟩
          change ‖lp.single 2 j (t j • f j c)‖ ≤ _
          rw [lp.norm_single (by norm_num : 0 < (2:ENNReal)),norm_smul,Real.norm_of_nonneg (ht j).le]
          simp only [wedgeLabel,wedgeTest,wedgeMass,dite_true,eq_mp_eq_cast,cast_eq,abs_mul,abs_of_pos (ht j)]
          simp_rw [mul_left_comm (μ j _) (t j),← Finset.mul_sum]
          simpa only [mul_left_comm (t j) 4] using mul_le_mul_of_nonneg_left (hC j c) (ht j).le
      rw [dist_eq_norm,mul_add]
      exact (norm_sub_le _ _).trans (add_le_add (hr x) (hr y))
  have hdec : LipschitzWith 1 (wedgeDecode t e) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (wedgePoint t e (wedgeDecode t e x)) (wedgePoint t e (wedgeDecode t e y)) ≤ (1:ℝ)*dist x y
    rw [show wedgePoint t e (wedgeDecode t e x) = x.val from Classical.choose_spec x.property,
        show wedgePoint t e (wedgeDecode t e y) = y.val from Classical.choose_spec y.property,one_mul]
    rfl
  exact (Summing.piLExtended_precompose (wedgeImage t f) (wedgeDecode t e) hdec 1 (by norm_num)).trans hdom

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.wedgeImage_none_dist
#print axioms FarmerJohnson.IntegralBlock.wedgeImage_same_dist
#print axioms FarmerJohnson.IntegralBlock.wedgeImage_cross_dist_le
#print axioms FarmerJohnson.IntegralBlock.wedgeMap_summing
