import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite Rademacher expectations. The recursive expectation averages the
two possible signs at each coordinate with probability 1/2. -/
namespace FarmerJohnson.Rademacher

noncomputable def average : List ℝ → (ℝ → ℝ) → ℝ
  | [], f => f 0
  | a :: l, f => (average l (fun x => f (a + x)) +
                  average l (fun x => f (-a + x))) / 2

theorem average_mono (l : List ℝ) (f g : ℝ → ℝ) (h : ∀ x, f x ≤ g x) :
    average l f ≤ average l g := by
  induction l generalizing f g with
  | nil => exact h 0
  | cons a l ih =>
    simp only [average]
    linarith [ih (fun x => f (a+x)) (fun x => g (a+x)) (fun x => h (a+x)),
      ih (fun x => f (-a+x)) (fun x => g (-a+x)) (fun x => h (-a+x))]

theorem average_const (l : List ℝ) (c : ℝ) : average l (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [average, ih]; ring

theorem average_add (l : List ℝ) (f g : ℝ → ℝ) :
    average l (fun x => f x + g x) = average l f + average l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    simp only [average, ih]; ring

theorem average_mul (l : List ℝ) (c : ℝ) (f : ℝ → ℝ) :
    average l (fun x => c * f x) = c * average l f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [average, ih]; ring

theorem average_nonneg (l : List ℝ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ average l f := by
  simpa only [average_const] using average_mono l (fun _ => 0) f hf

theorem average_cons_pair (a : ℝ) (l : List ℝ) (f : ℝ → ℝ) :
    average (a :: l) f =
      average l (fun x => (f (a+x)+f (-a+x))/2) := by
  simp only [average]
  have h : (fun x => (f (a+x)+f (-a+x))/2) =
      (fun x => (1/2:ℝ) * (f (a+x)+f (-a+x))) := by funext x; ring
  rw [h, average_mul, average_add]
  ring

noncomputable def second (l : List ℝ) : ℝ := average l (fun x => x^2)
noncomputable def fourth (l : List ℝ) : ℝ := average l (fun x => x^4)

theorem second_cons (a : ℝ) (l : List ℝ) :
    second (a :: l) = a^2 + second l := by
  unfold second
  rw [average_cons_pair]
  have h : (fun x : ℝ => ((a+x)^2+(-a+x)^2)/2) = (fun x => a^2 + x^2) := by
    funext x; ring
  rw [h, average_add, average_const]

theorem fourth_cons (a : ℝ) (l : List ℝ) :
    fourth (a :: l) = a^4 + 6*a^2*second l + fourth l := by
  unfold fourth second
  rw [average_cons_pair]
  have h : (fun x : ℝ => ((a+x)^4+(-a+x)^4)/2) =
      (fun x => (a^4 + (6*a^2)*x^2) + x^4) := by
    funext x; ring
  rw [h, average_add, average_add, average_const, average_mul]

theorem second_exact (l : List ℝ) : second l = (l.map (fun a => a^2)).sum := by
  induction l with
  | nil => norm_num [second, average]
  | cons a l ih => simp [second_cons, ih]

theorem fourth_exact (l : List ℝ) :
    fourth l = 3 * (second l)^2 - 2*(l.map (fun a => a^4)).sum := by
  induction l with
  | nil => norm_num [fourth, second, average]
  | cons a l ih =>
    rw [fourth_cons, second_cons, ih]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem fourth_upper (l : List ℝ) : fourth l ≤ 3*(second l)^2 := by
  rw [fourth_exact]
  have h : 0 ≤ (l.map (fun a => a^4)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      positivity
  linarith

theorem second_nonneg (l : List ℝ) : 0 ≤ second l :=
  average_nonneg l _ (fun x => sq_nonneg x)

theorem fourth_nonneg (l : List ℝ) : 0 ≤ fourth l :=
  average_nonneg l _ (fun x => by positivity)

end FarmerJohnson.Rademacher

#print axioms FarmerJohnson.Rademacher.average_mono
#print axioms FarmerJohnson.Rademacher.average_const
#print axioms FarmerJohnson.Rademacher.average_add
#print axioms FarmerJohnson.Rademacher.average_mul
#print axioms FarmerJohnson.Rademacher.average_nonneg
#print axioms FarmerJohnson.Rademacher.average_cons_pair
#print axioms FarmerJohnson.Rademacher.second_cons
#print axioms FarmerJohnson.Rademacher.fourth_cons
#print axioms FarmerJohnson.Rademacher.second_exact
#print axioms FarmerJohnson.Rademacher.fourth_exact
#print axioms FarmerJohnson.Rademacher.fourth_upper
#print axioms FarmerJohnson.Rademacher.second_nonneg
#print axioms FarmerJohnson.Rademacher.fourth_nonneg
