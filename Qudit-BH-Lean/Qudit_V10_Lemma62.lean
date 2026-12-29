import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace QuditFourth
noncomputable section
open Classical
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Quad (α : Type*) := α × α × α × α

-- A coordinate has even multiplicities precisely when its four labels
-- admit one of the three pairings. Real-valued kernel avoids probabilistic infrastructure.
def A {α : Type*} (q : Quad α) : Prop := q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2
def B {α : Type*} (q : Quad α) : Prop := q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2
def C {α : Type*} (q : Quad α) : Prop := q.2.1 = q.2.2.1 ∧ q.1 = q.2.2.2

def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

def pairKernel {α : Type*} (q : Quad α) : ℝ := ind (A q ∨ B q ∨ C q)

theorem kernel_le_sum {α : Type*} (q : Quad α) :
    pairKernel q ≤ ind (A q) + ind (B q) + ind (C q) := by
  unfold pairKernel ind
  by_cases hA : A q <;> by_cases hB : B q <;> by_cases hC : C q <;> simp [hA,hB,hC]

def amp {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := Real.sqrt (∑ a, f a ^ 2)

theorem amp_nonneg {α : Type*} [Fintype α] (f : α → ℝ) : 0 ≤ amp f := Real.sqrt_nonneg _

theorem amp_sq {α : Type*} [Fintype α] (f : α → ℝ) : amp f ^ 2 = ∑ a, f a ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def wt {α : Type*} (f g h k : α → ℝ) (q : Quad α) : ℝ :=
   f q.1 * g q.2.1 * h q.2.2.1 * k q.2.2.2

theorem wt_nonneg {α : Type*} (f g h k : α → ℝ)
  (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) (hk : ∀ i, 0 ≤ k i) (q : Quad α) : 0 ≤ wt f g h k q := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (hf _) (hg _)) (hh _)) (hk _)

theorem sum_if_const {α : Type*} [Fintype α] (p : Prop) (f : α → ℝ) :
    (∑ a, if p then f a else 0) = if p then ∑ a, f a else 0 := by
  by_cases h : p <;> simp [h]

theorem sum_A {α : Type*} [Fintype α] (f g h k : α → ℝ) :
    (∑ q : Quad α, ind (A q) * wt f g h k q) = (∑ a, f a * g a) * (∑ b, h b * k b) := by
  classical
  simp only [Fintype.sum_prod_type, ind, A, wt, ite_and, ite_mul, one_mul, zero_mul]
  simp_rw [sum_if_const, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem sum_B {α : Type*} [Fintype α] (f g h k : α → ℝ) :
    (∑ q : Quad α, ind (B q) * wt f g h k q) = (∑ a, f a * h a) * (∑ b, g b * k b) := by
  classical
  simp only [Fintype.sum_prod_type, ind, B, wt, ite_and, ite_mul, one_mul, zero_mul]
  simp_rw [sum_if_const, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem sum_C {α : Type*} [Fintype α] (f g h k : α → ℝ) :
    (∑ q : Quad α, ind (C q) * wt f g h k q) = (∑ a, f a * k a) * (∑ b, g b * h b) := by
  classical
  simp only [Fintype.sum_prod_type, ind, C, wt, ite_and, ite_mul, one_mul, zero_mul]
  simp_rw [sum_if_const, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem sum_pair_le {α : Type*} [Fintype α] (f g h k : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) (hk : ∀ i, 0 ≤ k i) :
    (∑ q : Quad α, pairKernel q * wt f g h k q) ≤ 3 * amp f * amp g * amp h * amp k := by
  have pa : (∑ a, f a * g a) * (∑ b, h b * k b) ≤ (amp f * amp g) * (amp h * amp k) :=
    mul_le_mul (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
      (Finset.sum_nonneg fun x hx => mul_nonneg (hh x) (hk x))
      (mul_nonneg (amp_nonneg _) (amp_nonneg _))
  have pb : (∑ a, f a * h a) * (∑ b, g b * k b) ≤ (amp f * amp h) * (amp g * amp k) :=
    mul_le_mul (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
      (Finset.sum_nonneg fun x hx => mul_nonneg (hg x) (hk x))
      (mul_nonneg (amp_nonneg _) (amp_nonneg _))
  have pc : (∑ a, f a * k a) * (∑ b, g b * h b) ≤ (amp f * amp k) * (amp g * amp h) :=
    mul_le_mul (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
      (Finset.sum_nonneg fun x hx => mul_nonneg (hg x) (hh x))
      (mul_nonneg (amp_nonneg _) (amp_nonneg _))
  calc
    _ ≤ ∑ q : Quad α, (ind (A q) + ind (B q) + ind (C q)) * wt f g h k q :=
      Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (kernel_le_sum q) (wt_nonneg f g h k hf hg hh hk q)
    _ = (∑ a, f a * g a) * (∑ b, h b * k b) + (∑ a, f a * h a) * (∑ b, g b * k b) + (∑ a, f a * k a) * (∑ b, g b * h b) := by
      simp only [add_mul, Finset.sum_add_distrib, sum_A, sum_B, sum_C]
    _ ≤ _ := by
      calc
        _ ≤ _ := add_le_add (add_le_add pa pb) pc
        _ = _ := by ring

universe u
def Words (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => α × Words α n

instance instWordsFintype {α : Type*} [Fintype α] (n : ℕ) : Fintype (Words α n) := by
  induction n with
  | zero => unfold Words; infer_instance
  | succ n ih => unfold Words; infer_instance

def splitQuad {α β : Type*} : Quad (α × β) ≃ Quad α × Quad β where
  toFun q := ((q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1),
              (q.1.2, q.2.1.2, q.2.2.1.2, q.2.2.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2.1, q.2.2.1),
               (q.1.2.2.1, q.2.2.2.1), (q.1.2.2.2, q.2.2.2.2))
  left_inv q := by rcases q with ⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩,⟨d,w⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨a,b,c,d⟩,⟨x,y,z,w⟩⟩; rfl

def tensorKernel {α : Type*} : (n : ℕ) → Quad (Words α n) → ℝ
  | 0, q => 1
  | n+1, q => pairKernel (splitQuad q).1 * tensorKernel n (splitQuad q).2

theorem pairKernel_nonneg {α : Type*} (q : Quad α) : 0 ≤ pairKernel q := ind_nonneg _

theorem tensorKernel_nonneg {α : Type*} (n : ℕ) (q : Quad (Words α n)) : 0 ≤ tensorKernel n q := by
  induction n with
  | zero => simp [tensorKernel]
  | succ n ih => exact mul_nonneg (pairKernel_nonneg _) (ih _)

theorem amp_fiber {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
  amp (fun a : α => amp (fun x : β => f (a,x))) = amp f := by
  unfold amp
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

-- Fintype sum in the head/tail coordinates.
theorem sum_quad_split {α β : Type*} [Fintype α] [Fintype β] (f : Quad (α × β) → ℝ) :
   (∑ q, f q) = ∑ p : Quad α, ∑ t : Quad β, f (splitQuad.symm (p,t)) := by
  rw [← Fintype.sum_prod_type (f := fun q : Quad α × Quad β => f (splitQuad.symm q))]
  apply Fintype.sum_equiv splitQuad
  intro q
  simp


/-- The full mixed parity moment inequality. It is stronger than the
  scalar Rademacher fourth-moment bound needed by Lemma 6.2. -/
theorem mixed_moment {α : Type*} [Fintype α] (n : ℕ)
    (f g h k : Words α n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hh : ∀ i, 0 ≤ h i) (hk : ∀ i, 0 ≤ k i) :
    (∑ q : Quad (Words α n), tensorKernel n q * wt f g h k q) ≤
      (3 : ℝ)^n * amp f * amp g * amp h * amp k := by
  induction n with
  | zero =>
    change (∑ q : Quad PUnit, 1 * wt f g h k q) ≤ (3 : ℝ)^0 * amp f * amp g * amp h * amp k
    change (∑ q : Quad PUnit, 1 * wt f g h k q) ≤
      (3 : ℝ)^0 * @amp PUnit _ f * @amp PUnit _ g * @amp PUnit _ h * @amp PUnit _ k
    simp [wt, Fintype.sum_prod_type, amp, Real.sqrt_sq, hf, hg, hh, hk]
  | succ n ih =>
    let F (a : α) : ℝ := amp (fun t : Words α n => f (a,t))
    let G (a : α) : ℝ := amp (fun t : Words α n => g (a,t))
    let H (a : α) : ℝ := amp (fun t : Words α n => h (a,t))
    let K (a : α) : ℝ := amp (fun t : Words α n => k (a,t))
    change (∑ q : Quad (α × Words α n), tensorKernel (n+1) q * wt f g h k q) ≤
      (3 : ℝ)^(n+1) * amp f * amp g * amp h * amp k
    rw [sum_quad_split]
    simp only [tensorKernel, Equiv.apply_symm_apply]
    calc
      _ = ∑ p : Quad α, pairKernel p * ∑ t : Quad (Words α n),
          tensorKernel n t * wt (fun x => f (p.1,x)) (fun x => g (p.2.1,x))
            (fun x => h (p.2.2.1,x)) (fun x => k (p.2.2.2,x)) t := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        unfold wt splitQuad
        simp only [Equiv.coe_fn_symm_mk]
        ring
      _ ≤ ∑ p : Quad α, pairKernel p * ((3 : ℝ)^n * wt F G H K p) := by
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (pairKernel_nonneg p)
        dsimp [F, G, H, K, wt]
        convert ih (fun x => f (p.1,x)) (fun x => g (p.2.1,x))
          (fun x => h (p.2.2.1,x)) (fun x => k (p.2.2.2,x))
          (fun x => hf _) (fun x => hg _) (fun x => hh _) (fun x => hk _) using 1 <;> ring
      _ = (3 : ℝ)^n * ∑ p : Quad α, pairKernel p * wt F G H K p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ (3 : ℝ)^n * (3 * amp F * amp G * amp H * amp K) :=
        mul_le_mul_of_nonneg_left
          (sum_pair_le F G H K (fun x => amp_nonneg _) (fun x => amp_nonneg _)
            (fun x => amp_nonneg _) (fun x => amp_nonneg _)) (by positivity)
      _ = _ := by
        dsimp [F,G,H,K]
        rw [amp_fiber, amp_fiber, amp_fiber, amp_fiber, pow_succ]
        ring

def letterCount {α : Type*} (q : Quad α) (x : α) : ℕ :=
   (if q.1 = x then 1 else 0) + (if q.2.1 = x then 1 else 0) +
   (if q.2.2.1 = x then 1 else 0) + (if q.2.2.2 = x then 1 else 0)

theorem pairing_iff_even {α : Type*} (q : Quad α) :
    (A q ∨ B q ∨ C q) ↔ (∀ x, letterCount q x % 2 = 0) := by
  classical
  rcases q with ⟨a,b,c,d⟩
  simp only [A, B, C, letterCount, Prod.fst, Prod.snd]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) x <;>
      split <;> split <;> simp_all
  · intro hp
    have ha := hp a
    by_cases hab : b = a <;> by_cases hac : c = a <;> by_cases had : d = a
    all_goals simp [hab, hac, had] at ha
    all_goals try (simp [hab, hac, had])
    · left
      by_contra hn
      have hc := hp c
      simp [hab, Ne.symm hac, Ne.symm hn] at hc
    · right
      by_contra hn
      have hb := hp b
      simp [hac, Ne.symm hab, Ne.symm hn] at hb
    · by_contra hn
      have hb := hp b
      simp [had, Ne.symm hab, Ne.symm hn] at hb

/-- The fourth moment bound in the parity model, with the exact factor 3^r. -/
theorem fourth_moment {α : Type*} [Fintype α] (n : ℕ)
    (f : Words α n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ q : Quad (Words α n), tensorKernel n q * wt f f f f q) ≤
      (3 : ℝ)^n * (∑ i, f i ^ 2)^2 := by
  calc
    _ ≤ _ := mixed_moment n f f f f hf hf hf hf
    _ = _ := by rw [← amp_sq f]; ring

/-- The mixed fourth moment bound specialized to pairs of coefficients.
    This is the estimate after the site-wise restrictions in Lemma 6.2. -/
theorem mixed_pair_moment {α : Type*} [Fintype α] (n : ℕ)
    (f g : Words α n → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ q : Quad (Words α n), tensorKernel n q * wt f f g g q) ≤
      (3 : ℝ)^n * (∑ i, f i ^ 2) * (∑ i, g i ^ 2) := by
  calc
    _ ≤ _ := mixed_moment n f f g g hf hf hg hg
    _ = _ := by rw [← amp_sq f, ← amp_sq g]; ring

#print axioms pairing_iff_even
#print axioms mixed_moment
#print axioms fourth_moment
#print axioms mixed_pair_moment

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

def flip {α : Type*} (x : α) (s : α → Bool) : α → Bool :=
  fun y => if y = x then !(s y) else s y

def flipEquiv {α : Type*} (x : α) : (α → Bool) ≃ (α → Bool) where
  toFun := flip x
  invFun := flip x
  left_inv s := by funext y; by_cases h : y = x <;> simp [flip,h]
  right_inv s := by funext y; by_cases h : y = x <;> simp [flip,h]

def signQuad {α : Type*} (s : α → Bool) (q : Quad α) : ℝ :=
  sign (s q.1) * sign (s q.2.1) * sign (s q.2.2.1) * sign (s q.2.2.2)

theorem sign_flip {α : Type*} (x y : α) (s : α → Bool) :
    sign (flip x s y) = (-1 : ℝ)^(if y = x then 1 else 0 : ℕ) * sign (s y) := by
  by_cases hy : y = x <;> simp [flip,hy,sign_not]

theorem signQuad_flip {α : Type*} (x : α) (s : α → Bool) (q : Quad α) :
    signQuad (flip x s) q = (-1 : ℝ)^(letterCount q x) * signQuad s q := by
  simp only [signQuad, letterCount, sign_flip, pow_add]
  ring

theorem signQuad_eq_one {α : Type*} (q : Quad α) (s : α → Bool)
    (h : A q ∨ B q ∨ C q) : signQuad s q = 1 := by
  rcases q with ⟨a,b,c,d⟩
  rcases h with h | h | h
  · change a = b ∧ c = d at h
    obtain ⟨rfl,rfl⟩ := h
    dsimp [signQuad]
    calc
      _ = sign (s a)^2 * sign (s c)^2 := by ring
      _ = 1 := by rw [sign_sq, sign_sq, one_mul]
  · change a = c ∧ b = d at h
    obtain ⟨rfl,rfl⟩ := h
    dsimp [signQuad]
    calc
      _ = sign (s a)^2 * sign (s b)^2 := by ring
      _ = 1 := by rw [sign_sq, sign_sq, one_mul]
  · change b = c ∧ a = d at h
    obtain ⟨rfl,rfl⟩ := h
    dsimp [signQuad]
    calc
      _ = sign (s a)^2 * sign (s b)^2 := by ring
      _ = 1 := by rw [sign_sq, sign_sq, one_mul]

theorem odd_sign_power (n : ℕ) (h : n % 2 ≠ 0) : (-1 : ℝ)^n = -1 := by
  have he : n = 2*(n/2)+1 := by omega
  conv_lhs => rw [he, pow_add, pow_mul]
  norm_num

/-- Finite uniform Rademacher expectation of four signs, exactly. -/
theorem rademacher_quad {α : Type*} [Fintype α] (q : Quad α) :
    (∑ s : α → Bool, signQuad s q) / (Fintype.card (α → Bool) : ℝ) = pairKernel q := by
  classical
  by_cases hp : A q ∨ B q ∨ C q
  · simp [pairKernel,ind,hp,signQuad_eq_one q _ hp]
  · have hodd : ∃ x, letterCount q x % 2 ≠ 0 := by
      rw [pairing_iff_even] at hp
      push_neg at hp
      exact hp
    obtain ⟨x,hx⟩ := hodd
    have heq : (∑ s : α → Bool, signQuad (flip x s) q) = ∑ s : α → Bool, signQuad s q := by
      apply Fintype.sum_equiv (flipEquiv x)
      intro s
      rfl
    simp_rw [signQuad_flip, odd_sign_power _ hx, neg_one_mul, Finset.sum_neg_distrib] at heq
    have hz : (∑ s : α → Bool, signQuad s q) = 0 := by linarith
    simp [hz,pairKernel,ind,hp]

#print axioms rademacher_quad

/-- The sign monomial attached to a word of length n. Families are
    independent because the sample space is their Cartesian product. -/
def tensorSign {α : Type*} : (n : ℕ) → Words (α → Bool) n → Words α n → ℝ
  | 0, _, _ => 1
  | n+1, s, w => sign (s.1 w.1) * tensorSign n s.2 w.2

def tensorSignQuad {α : Type*} (n : ℕ) (s : Words (α → Bool) n) (q : Quad (Words α n)) : ℝ :=
    tensorSign n s q.1 * tensorSign n s q.2.1 *
      tensorSign n s q.2.2.1 * tensorSign n s q.2.2.2

theorem tensorSignQuad_succ {α : Type*} (n : ℕ) (s : Words (α → Bool) (n+1)) (q : Quad (Words α (n+1))) :
    tensorSignQuad (n+1) s q =
      signQuad s.1 (splitQuad q).1 * tensorSignQuad n s.2 (splitQuad q).2 := by
  simp only [tensorSignQuad, tensorSign, signQuad, splitQuad, Equiv.coe_fn_mk]
  ring

/-- Exact identity between the tensor parity kernel and the expectation
    of the four independent sign monomials in the manuscript. -/
theorem rademacher_tensor {α : Type*} [Fintype α] (n : ℕ) (q : Quad (Words α n)) :
    (∑ s : Words (α → Bool) n, tensorSignQuad n s q) /
      (Fintype.card (Words (α → Bool) n) : ℝ) = tensorKernel n q := by
  classical
  induction n with
  | zero =>
    change ((∑ s : PUnit, tensorSignQuad 0 s q) / (Fintype.card PUnit : ℝ)) = 1
    simp [tensorSignQuad,tensorSign]
  | succ n ih =>
    change ((∑ s : (α → Bool) × Words (α → Bool) n, tensorSignQuad (n+1) s q) /
      (Fintype.card ((α → Bool) × Words (α → Bool) n) : ℝ)) =
      pairKernel (splitQuad q).1 * tensorKernel n (splitQuad q).2
    rw [Fintype.sum_prod_type]
    simp_rw [tensorSignQuad_succ, ← Finset.mul_sum]
    rw [← Finset.sum_mul, Fintype.card_prod, Nat.cast_mul, ← div_mul_div_comm,
      rademacher_quad, ih]

#print axioms rademacher_tensor

/-- The same parity predicate, stated in terms of all even letter multiplicities. -/
def tensorParity {α : Type*} : (n : ℕ) → Quad (Words α n) → Prop
  | 0, _ => True
  | n+1, q => (∀ x, letterCount (splitQuad q).1 x % 2 = 0) ∧ tensorParity n (splitQuad q).2

theorem tensorKernel_eq_ind {α : Type*} (n : ℕ) (q : Quad (Words α n)) :
    tensorKernel n q = ind (tensorParity n q) := by
  induction n with
  | zero => simp [tensorKernel, tensorParity, ind]
  | succ n ih =>
    by_cases hp : ∀ x, letterCount (splitQuad q).1 x % 2 = 0 <;>
      by_cases ht : tensorParity n (splitQuad q).2 <;>
      simp [tensorKernel, ih, pairKernel, pairing_iff_even, tensorParity, ind, hp, ht]

theorem tensorKernel_one {α : Type*} (n : ℕ) (q : Quad (Words α n)) :
    tensorKernel n q = 1 ↔ tensorParity n q := by
  rw [tensorKernel_eq_ind]
  simp [ind]

/-- All parity kernel values are 0 or 1 (not only nonnegative). -/
theorem tensorKernel_zero_or_one {α : Type*} (n : ℕ) (q : Quad (Words α n)) :
    tensorKernel n q = 0 ∨ tensorKernel n q = 1 := by
  rw [tensorKernel_eq_ind]
  unfold ind
  split <;> simp

#print axioms tensorKernel_eq_ind
#print axioms tensorKernel_one
#print axioms tensorKernel_zero_or_one
end
end QuditFourth
