import BHProgressions.Grid
import BHProgressions.Reflection
import BHProgressions.ReflectionPower
import BHProgressions.ReflectionFourier
import BHProgressions.MainReduction

/-!
# Integration of the finite reflection argument
Pellegrino–Teixeira, arXiv:2610.36887.

The hypotheses on the original polynomial are a nonzero finite support,
unit squared coefficient mass, a bounded integer frequency box, and the
pointwise squared-modulus inequality with the coefficient norm on the
right. The finite grid, Fourier reflection estimate, and scalar tail
threshold are constructed below.
-/

open scoped BigOperators

namespace BHProgressions.ZReflection

open BHProgressions

abbrev Frequency (d : ℕ) := Fin d → ℤ
abbrev GridIndex (N d : ℕ) := Fin d → ZMod N

noncomputable def gridChar {N d : ℕ} [NeZero N]
    (ν : Frequency d) (x : GridIndex N d) : ℂ :=
  Grid.frequency ν x

noncomputable def gridWeight (N d : ℕ) [NeZero N] (_ : GridIndex N d) : ℝ :=
  (Fintype.card (GridIndex N d) : ℝ)⁻¹

/-- The two-frequency orthogonality needed for reflection, obtained from
the concrete grid theorem by taking its third frequency equal to zero. -/
theorem grid_orth {N d : ℕ} [NeZero N] (ν δ : Frequency d)
    (hbox : ∀ j, -(N : ℤ) < (ν-δ) j ∧ (ν-δ) j < (N : ℤ)) :
    ReflectionFourier.avg Finset.univ (gridWeight N d)
      (fun x => gridChar ν x * star (gridChar δ x)) =
      if ν = δ then 1 else 0 := by
  classical
  have h := Grid.uniform_weighted_extraction (N := N) ν δ 0
    (fun j => by simpa only [sub_zero] using hbox j)
  simpa only [ReflectionFourier.avg, gridWeight, gridChar, neg_zero,
    Grid.frequency_zero_apply, mul_one, sub_eq_zero] using h

/-- On a frequency box of radius B, a denominator larger than 2B
gives all orthogonality relations needed for one reflected pair. -/
theorem grid_reflected_coeff {N d B : ℕ} [NeZero N]
    (S : Finset (Frequency d)) (b : Frequency d → ℂ)
    (β : Frequency d) (η : ℝ)
    (hβ : β ∈ S) (hS : 0 ∉ S) (hb : ∀ ν ∉ S, b ν = 0)
    (hbox : ∀ ν ∈ S, ∀ j, -(B : ℤ) ≤ ν j ∧ ν j ≤ (B : ℤ))
    (hN : 2*B < N)
    (hbound : ∀ x : GridIndex N d,
      ‖1 + ReflectionFourier.trig S b gridChar x‖^2 ≤ 1+η) :
    ‖b β + star (b (-β))‖ ≤ η := by
  classical
  have hβ0 : β ≠ 0 := by
    intro h
    exact hS (h ▸ hβ)
  have hB0 : (0 : ℤ) ≤ (B : ℤ) := by positivity
  have hN' : (2 : ℤ)*(B : ℤ) < (N : ℤ) := by exact_mod_cast hN
  refine ReflectionFourier.reflection_coefficient_bound
    Finset.univ (gridWeight N d) S b gridChar β η hβ0 hS hb
    (fun _ _ => by unfold gridWeight; positivity)
    (Grid.uniform_weight_sum_one (N := N) (d := d))
    (fun x _ => Grid.frequency_zero_apply x)
    (fun x _ => Grid.frequency_neg β x)
    (fun x _ => Grid.frequency_norm β x) ?_
    (fun x _ => hbound x)
  intro ν hν δ hδ
  have hν' : ∀ j, -(B : ℤ) ≤ ν j ∧ ν j ≤ (B : ℤ) := by
    rcases hν with hmem | rfl
    · exact hbox ν hmem
    · intro j
      simp only [Pi.zero_apply]
      constructor <;> linarith
  have hδ' : ∀ j, -(B : ℤ) ≤ δ j ∧ δ j ≤ (B : ℤ) := by
    rcases hδ with hz | hδβ | hδneg
    · rw [hz]
      intro j
      simp only [Pi.zero_apply]
      constructor <;> linarith
    · rw [hδβ]
      exact hbox β hβ
    · rw [hδneg]
      intro j
      obtain ⟨hl, hu⟩ := hbox β hβ j
      simp only [Pi.neg_apply]
      constructor <;> linarith
  apply grid_orth
  intro j
  obtain ⟨hνl, hνu⟩ := hν' j
  obtain ⟨hδl, hδu⟩ := hδ' j
  simp only [Pi.sub_apply]
  constructor <;> linarith

noncomputable def mass {G : Type*} (S : Finset G) (b : G → ℂ) : ℝ :=
  ∑ ν ∈ S, ‖b ν‖^2

noncomputable def powerMass {G : Type*} (S : Finset G) (b : G → ℂ)
    (s : ℝ) : ℝ :=
  ∑ ν ∈ S, (‖b ν‖^2)^s

/-- No reflected pair means every reflected-coefficient bound is a
bound on one coefficient. Therefore the total normalized mass obeys
the scalar lower threshold from the reflection argument. -/
theorem grid_nonprogression_mass {N d B : ℕ} [NeZero N]
    (S : Finset (Frequency d)) (b : Frequency d → ℂ) (s : ℝ)
    (hcard : S.Nonempty) (hS : 0 ∉ S) (hb : ∀ ν ∉ S, b ν = 0)
    (hpair : ∀ β ∈ S, -β ∉ S)
    (hbox : ∀ ν ∈ S, ∀ j, -(B : ℤ) ≤ ν j ∧ ν j ≤ (B : ℤ))
    (hN : 2*B < N) (hs : 3/4 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 < mass S b)
    (hbound : ∀ x : GridIndex N d,
      ‖1 + ReflectionFourier.trig S b gridChar x‖^2 ≤
        (1+powerMass S b s)^(1/s)) :
    1/(16*(S.card : ℝ)^3) ≤ mass S b := by
  classical
  let t := mass S b
  let u := powerMass S b s
  let η := (1+u)^(1/s)-1
  have hpoint : ∀ x : GridIndex N d,
      ‖1 + ReflectionFourier.trig S b gridChar x‖^2 ≤ 1+η := by
    intro x
    have hx := hbound x
    change ‖1 + ReflectionFourier.trig S b gridChar x‖^2 ≤ (1+u)^(1/s) at hx
    change ‖1 + ReflectionFourier.trig S b gridChar x‖^2 ≤
       1+((1+u)^(1/s)-1)
    linarith only [hx]
  have hc : ∀ β ∈ S, ‖b β‖ ≤ η := by
    intro β hβ
    have h := grid_reflected_coeff (N := N) (B := B) S b β η hβ hS hb
      hbox hN hpoint
    simpa [hb (-β) (hpair β hβ)] using h
  have hη : 0 ≤ η := by
    obtain ⟨β, hβ⟩ := hcard
    exact (norm_nonneg (b β)).trans (hc β hβ)
  have hmass : t ≤ (S.card : ℝ)*η^2 :=
    Reflection.squared_mass_bound S b η hη hc
  have hJ : 1 ≤ (S.card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr hcard)
  have hdist : Real.sqrt t ≤ Real.sqrt (S.card : ℝ)*η := by
    calc
      _ ≤ Real.sqrt ((S.card : ℝ)*η^2) := Real.sqrt_le_sqrt hmass
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hη]
  exact ReflectionPower.nonprogression_mass_lower S (fun ν => ‖b ν‖^2)
    (S.card : ℝ) t u s hJ le_rfl hs hs1 (fun _ => sq_nonneg _)
    ht rfl rfl hdist

section Translate

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def tailFreq (S : Finset G) (a : G) : Finset G :=
  (S.erase a).image (fun γ => γ-a)

omit [DecidableEq G] in
theorem translation_injective (a : G) : Function.Injective (fun γ : G => γ-a) := by
  intro x y h
  change x-a = y-a at h
  calc
    x = x-a+a := by abel
    _ = y-a+a := by rw [h]
    _ = y := by abel

theorem mem_tailFreq (S : Finset G) (a β : G) :
    β ∈ tailFreq S a ↔ β ≠ 0 ∧ a+β ∈ S := by
  constructor
  · intro h
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hγ
    have heq : a+(γ-a) = γ := by abel
    exact ⟨sub_ne_zero.mpr hne, by simpa only [heq] using hmem⟩
  · rintro ⟨hne, hmem⟩
    have hne' : a+β ≠ a := by
      intro h
      apply hne
      calc
        β = (a+β)-a := by abel
        _ = a-a := by rw [h]
        _ = 0 := sub_self a
    exact Finset.mem_image.mpr ⟨a+β, Finset.mem_erase.mpr ⟨hne', hmem⟩, by abel⟩

theorem tailFreq_card (S : Finset G) (a : G) (ha : a ∈ S) :
    (tailFreq S a).card = S.card-1 := by
  unfold tailFreq
  rw [Finset.card_image_of_injective _ (translation_injective a),
    Finset.card_erase_of_mem ha]

theorem tailFreq_no_pair (S : Finset G) (a : G)
    (hcenter : ¬ MainReduction.progressionCenter S a) :
    ∀ β ∈ tailFreq S a, -β ∉ tailFreq S a := by
  intro β hβ hneg
  obtain ⟨hne, hp⟩ := (mem_tailFreq S a β).mp hβ
  have hm := ((mem_tailFreq S a (-β)).mp hneg).2
  exact hcenter ⟨β, hne, by simpa only [sub_eq_add_neg] using hm, hp⟩

noncomputable def tailCoeff (S : Finset G) (c : G → ℂ) (a β : G) : ℂ :=
  if β ∈ tailFreq S a then c (a+β)/c a else 0

theorem tailCoeff_outside (S : Finset G) (c : G → ℂ) (a : G)
    (β : G) (h : β ∉ tailFreq S a) : tailCoeff S c a β = 0 := by
  simp [tailCoeff, h]

theorem tailCoeff_shift (S : Finset G) (c : G → ℂ) (a γ : G)
    (hγ : γ ∈ S.erase a) :
    tailCoeff S c a (γ-a) = c γ/c a := by
  have hm : γ-a ∈ tailFreq S a := Finset.mem_image.mpr ⟨γ, hγ, rfl⟩
  have heq : a+(γ-a) = γ := by abel
  simp [tailCoeff, hm, heq]

theorem mass_tail_eq (S : Finset G) (c : G → ℂ) (a : G) :
    mass (tailFreq S a) (tailCoeff S c a) =
      MainReduction.tailEnergy S c a / ‖c a‖^2 := by
  unfold mass
  calc
    _ = ∑ γ ∈ S.erase a, ‖tailCoeff S c a (γ-a)‖^2 := by
      unfold tailFreq
      exact Finset.sum_image (translation_injective a).injOn
    _ = ∑ γ ∈ S.erase a, ‖c γ‖^2/‖c a‖^2 := by
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [tailCoeff_shift S c a γ hγ, norm_div, div_pow]
    _ = _ := (Finset.sum_div (S.erase a) (fun γ => ‖c γ‖^2) (‖c a‖^2)).symm

theorem powerMass_tail_eq (S : Finset G) (c : G → ℂ) (a : G) (s : ℝ) :
    powerMass (tailFreq S a) (tailCoeff S c a) s =
      powerMass (S.erase a) c s / (‖c a‖^2)^s := by
  unfold powerMass
  calc
    _ = ∑ γ ∈ S.erase a, (‖tailCoeff S c a (γ-a)‖^2)^s := by
      unfold tailFreq
      exact Finset.sum_image (translation_injective a).injOn
    _ = ∑ γ ∈ S.erase a, (‖c γ‖^2)^s/(‖c a‖^2)^s := by
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [tailCoeff_shift S c a γ hγ, norm_div, div_pow,
        Real.div_rpow (sq_nonneg _) (sq_nonneg _)]
    _ = _ := (Finset.sum_div (S.erase a) (fun γ => (‖c γ‖^2)^s) ((‖c a‖^2)^s)).symm

theorem one_add_powerMass_tail (S : Finset G) (c : G → ℂ) (a : G) (s : ℝ)
    (ha : a ∈ S) (hca : c a ≠ 0) :
    1+powerMass (tailFreq S a) (tailCoeff S c a) s =
      powerMass S c s / (‖c a‖^2)^s := by
  have hden : 0 < (‖c a‖^2)^s :=
    Real.rpow_pos_of_pos (pow_pos (norm_pos_iff.mpr hca) 2) _
  have hsplit : powerMass (S.erase a) c s + (‖c a‖^2)^s =
      powerMass S c s :=
    Finset.sum_erase_add S (fun γ => (‖c γ‖^2)^s) ha
  rw [powerMass_tail_eq, ← hsplit, add_div, div_self hden.ne']
  ring

theorem normalized_power_norm (S : Finset G) (c : G → ℂ) (a : G) (s : ℝ)
    (ha : a ∈ S) (hca : c a ≠ 0) (hs : 0 < s) :
    (1+powerMass (tailFreq S a) (tailCoeff S c a) s)^(1/s) =
      (powerMass S c s)^(1/s)/‖c a‖^2 := by
  have hmass : 0 ≤ powerMass S c s := by
    unfold powerMass
    exact Finset.sum_nonneg fun γ _ => Real.rpow_nonneg (sq_nonneg _) s
  rw [one_add_powerMass_tail S c a s ha hca,
    Real.div_rpow hmass (Real.rpow_nonneg (sq_nonneg _) s)]
  have he : s*(1/s) = 1 := by field_simp [hs.ne']
  rw [← Real.rpow_mul (sq_nonneg ‖c a‖), he, Real.rpow_one]

/-- With unit original coefficient mass, the normalized and original
tail masses are related by τ=t/(1+t). -/
theorem normalized_tail_ratio (S : Finset G) (c : G → ℂ) (a : G)
    (ha : a ∈ S) (hca : c a ≠ 0) (henergy : MainReduction.energy S c = 1) :
    mass (tailFreq S a) (tailCoeff S c a) /
      (1+mass (tailFreq S a) (tailCoeff S c a)) =
        MainReduction.tailEnergy S c a := by
  let t := mass (tailFreq S a) (tailCoeff S c a)
  let e := MainReduction.tailEnergy S c a
  have hpos : 0 < ‖c a‖^2 := pow_pos (norm_pos_iff.mpr hca) 2
  have hmul : t*‖c a‖^2 = e :=
    (eq_div_iff hpos.ne').mp (mass_tail_eq S c a)
  have hsum : e+‖c a‖^2 = 1 := (MainReduction.energy_split S c ha).trans henergy
  have ht0 : 0 ≤ t := by
    change 0 ≤ ∑ β ∈ tailFreq S a, ‖tailCoeff S c a β‖^2
    exact Finset.sum_nonneg fun β _ => sq_nonneg _
  have hh : t*(e+‖c a‖^2) = t := by rw [hsum, mul_one]
  change t/(1+t) = e
  apply (div_eq_iff (show 1+t ≠ 0 by positivity)).2
  nlinarith

end Translate

/-- Translation and division by the central coefficient transform the
original concrete grid polynomial into 1+F. -/
theorem grid_trig_factor {N d : ℕ} [NeZero N]
    (S : Finset (Frequency d)) (c : Frequency d → ℂ) (a : Frequency d)
    (ha : a ∈ S) (hca : c a ≠ 0) (x : GridIndex N d) :
    (c a * gridChar a x) *
      (1 + ReflectionFourier.trig (tailFreq S a) (tailCoeff S c a) gridChar x) =
        ReflectionFourier.trig S c gridChar x := by
  classical
  have htail : ReflectionFourier.trig (tailFreq S a) (tailCoeff S c a) gridChar x =
      ∑ γ ∈ S.erase a, (c γ/c a)*gridChar (γ-a) x := by
    unfold ReflectionFourier.trig
    calc
      _ = ∑ γ ∈ S.erase a, tailCoeff S c a (γ-a)*gridChar (γ-a) x := by
        unfold tailFreq
        exact Finset.sum_image (translation_injective a).injOn
      _ = _ := Finset.sum_congr rfl fun γ hγ => by rw [tailCoeff_shift S c a γ hγ]
  calc
    _ = c a*gridChar a x +
        ∑ γ ∈ S.erase a, (c a*gridChar a x)*((c γ/c a)*gridChar (γ-a) x) := by
      rw [htail, mul_add, mul_one, Finset.mul_sum]
    _ = c a*gridChar a x + ∑ γ ∈ S.erase a, c γ*gridChar γ x := by
      congr 1
      apply Finset.sum_congr rfl
      intro γ hγ
      have hfreq : gridChar a x*gridChar (γ-a) x = gridChar γ x := by
        unfold gridChar
        have heq : a+(γ-a) = γ := by abel
        rw [← Grid.frequency_add, heq]
      have hc : c a*(c γ/c a) = c γ := by
        rw [mul_comm, div_mul_cancel₀ _ hca]
      calc
        _ = (c a*(c γ/c a))*(gridChar a x*gridChar (γ-a) x) := by ring
        _ = _ := by rw [hc, hfreq]
    _ = ReflectionFourier.trig S c gridChar x := by
      rw [add_comm]
      exact Finset.sum_erase_add S (fun γ => c γ*gridChar γ x) ha

theorem grid_norm_factor {N d : ℕ} [NeZero N]
    (S : Finset (Frequency d)) (c : Frequency d → ℂ) (a : Frequency d)
    (ha : a ∈ S) (hca : c a ≠ 0) (x : GridIndex N d) :
    ‖c a‖^2 * ‖1+ReflectionFourier.trig (tailFreq S a) (tailCoeff S c a)
       gridChar x‖^2 = ‖ReflectionFourier.trig S c gridChar x‖^2 := by
  have h := congrArg (fun z : ℂ => ‖z‖^2) (grid_trig_factor S c a ha hca x)
  simpa only [norm_mul, gridChar, Grid.frequency_norm, mul_one, mul_pow] using h

/-- The pointwise original coefficient-norm bound gives precisely the
normalized hypothesis to which the finite reflection estimate applies. -/
theorem grid_normalized_bound {N d : ℕ} [NeZero N]
    (S : Finset (Frequency d)) (c : Frequency d → ℂ) (a : Frequency d) (s : ℝ)
    (ha : a ∈ S) (hca : c a ≠ 0) (hs : 0 < s)
    (hbound : ∀ x : GridIndex N d,
      ‖ReflectionFourier.trig S c gridChar x‖^2 ≤ (powerMass S c s)^(1/s)) :
    ∀ x : GridIndex N d,
      ‖1+ReflectionFourier.trig (tailFreq S a) (tailCoeff S c a) gridChar x‖^2 ≤
        (1+powerMass (tailFreq S a) (tailCoeff S c a) s)^(1/s) := by
  intro x
  rw [normalized_power_norm S c a s ha hca hs]
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hca) 2)).2
  have h := grid_norm_factor S c a ha hca x
  nlinarith [hbound x]

/-- Ordinary torus evaluation of the finite trigonometric polynomial. -/
noncomputable def torusTrig {d : ℕ} (S : Finset (Frequency d))
    (c : Frequency d → ℂ) (z : Fin d → Circle) : ℂ :=
  ∑ γ ∈ S, c γ*((∏ j : Fin d, z j ^ γ j : Circle) : ℂ)

theorem grid_trig_is_torus {N d : ℕ} [NeZero N]
    (S : Finset (Frequency d)) (c : Frequency d → ℂ) (x : GridIndex N d) :
    ReflectionFourier.trig S c gridChar x = torusTrig S c (Grid.gridPoint x) := by
  unfold ReflectionFourier.trig torusTrig
  exact Finset.sum_congr rfl fun γ _ => by rw [gridChar, Grid.complex_monomial_eq]

/-- Fully integrated nonprogression tail obstruction on integer
frequency supports. The grid denominator is chosen, not assumed.
For homogeneous polynomial coefficients use s=m/(m+1).
The remaining input hbound is the original non-strict BH ratio bound
in the direction of a potential violating or equality polynomial. -/
theorem torus_nonprogression_tail {d B : ℕ}
    (S : Finset (Frequency d)) (c : Frequency d → ℂ) (a : Frequency d) (s : ℝ)
    (ha : a ∈ S) (hcard : 2 ≤ S.card)
    (hnz : ∀ γ ∈ S, c γ ≠ 0)
    (hnocenter : ¬ MainReduction.progressionCenter S a)
    (henergy : MainReduction.energy S c = 1)
    (hbox : ∀ ν ∈ S, ∀ j, -(B : ℤ) ≤ ν j ∧ ν j ≤ (B : ℤ))
    (hs : 3/4 ≤ s) (hs1 : s ≤ 1)
    (hbound : ∀ z : Fin d → Circle,
      ‖torusTrig S c z‖^2 ≤ (powerMass S c s)^(1/s)) :
    1/(16*((S.card-1 : ℕ) : ℝ)^3+1) ≤ MainReduction.tailEnergy S c a := by
  classical
  let N := 4*B+1
  letI : NeZero N := ⟨by dsimp [N]; omega⟩
  have hN : 2*(2*B) < N := by dsimp [N]; omega
  let T := tailFreq S a
  let b := tailCoeff S c a
  have hTcard : T.card = S.card-1 := tailFreq_card S a ha
  have hTpos : T.Nonempty := Finset.card_pos.mp (by omega)
  have hT0 : 0 ∉ T := by
    intro h
    exact ((mem_tailFreq S a 0).mp h).1 rfl
  have hb : ∀ ν ∉ T, b ν = 0 := tailCoeff_outside S c a
  have hpairs : ∀ β ∈ T, -β ∉ T := tailFreq_no_pair S a hnocenter
  have hTbox : ∀ ν ∈ T, ∀ j, -((2*B : ℕ) : ℤ) ≤ ν j ∧
      ν j ≤ ((2*B : ℕ) : ℤ) := by
    intro ν hν j
    have hm := ((mem_tailFreq S a ν).mp hν).2
    obtain ⟨hlo, hhi⟩ := hbox (a+ν) hm j
    obtain ⟨hal, hau⟩ := hbox a ha j
    simp only [Pi.add_apply] at hlo hhi
    push_cast
    constructor <;> linarith
  have hca := hnz a ha
  have hs0 : 0 < s := by linarith
  have hgrid : ∀ x : GridIndex N d,
      ‖ReflectionFourier.trig S c gridChar x‖^2 ≤ (powerMass S c s)^(1/s) := by
    intro x
    rw [grid_trig_is_torus]
    exact hbound (Grid.gridPoint x)
  have hnormgrid := grid_normalized_bound S c a s ha hca hs0 hgrid
  have htailpos : 0 < MainReduction.tailEnergy S c a :=
    MainReduction.positive_tail S c ha hcard hnz
  have ht : 0 < mass T b := by
    change 0 < mass (tailFreq S a) (tailCoeff S c a)
    rw [mass_tail_eq S c a]
    exact div_pos htailpos (pow_pos (norm_pos_iff.mpr hca) 2)
  have hlow := grid_nonprogression_mass (N := N) (B := 2*B) T b s
    hTpos hT0 hb hpairs hTbox hN hs hs1 ht hnormgrid
  have hc : 0 < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTpos
  have hn := Reflection.normalized_lower (T.card : ℝ) (mass T b) hc ht.le hlow
  change 1/(16*(T.card : ℝ)^3+1) ≤
    mass (tailFreq S a) (tailCoeff S c a) /
      (1+mass (tailFreq S a) (tailCoeff S c a)) at hn
  rw [normalized_tail_ratio S c a ha hca henergy, hTcard] at hn
  exact hn

end BHProgressions.ZReflection

#print axioms BHProgressions.ZReflection.grid_orth
#print axioms BHProgressions.ZReflection.grid_reflected_coeff
#print axioms BHProgressions.ZReflection.grid_nonprogression_mass
#print axioms BHProgressions.ZReflection.translation_injective
#print axioms BHProgressions.ZReflection.mem_tailFreq
#print axioms BHProgressions.ZReflection.tailFreq_card
#print axioms BHProgressions.ZReflection.tailFreq_no_pair
#print axioms BHProgressions.ZReflection.tailCoeff_outside
#print axioms BHProgressions.ZReflection.tailCoeff_shift
#print axioms BHProgressions.ZReflection.mass_tail_eq
#print axioms BHProgressions.ZReflection.powerMass_tail_eq
#print axioms BHProgressions.ZReflection.one_add_powerMass_tail
#print axioms BHProgressions.ZReflection.normalized_power_norm
#print axioms BHProgressions.ZReflection.normalized_tail_ratio
#print axioms BHProgressions.ZReflection.grid_trig_factor
#print axioms BHProgressions.ZReflection.grid_norm_factor
#print axioms BHProgressions.ZReflection.grid_normalized_bound
#print axioms BHProgressions.ZReflection.grid_trig_is_torus
#print axioms BHProgressions.ZReflection.torus_nonprogression_tail
