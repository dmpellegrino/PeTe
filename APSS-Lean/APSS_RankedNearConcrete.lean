import APSS_RankedBlockAssembly
import APSS_RectangularGaussianEnvelope

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 300000

/-- Lipschitz continuity of the actual Gaussian operator norm under a
deterministic squared-variance bound for its feasible bilinear tests. -/
theorem rankedNear_operator_lipschitz {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (σ : ℝ≥0)
    (henergy : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) →
      ∀ y : Fin m → ℝ, (∑ i, |y i|^v ≤ 1) →
      (∑ i, ∑ j, (A i j)^2*(x j)^2*(y i)^2) ≤ (σ:ℝ)^2) :
    LipschitzWith σ (fun z => matrixOperator p q (gaussianMatrix A z)) := by
  let P := MatrixTestBall n p × MatrixTestBall m v
  letI : Nonempty P := ⟨matrixTestZero n p hp,matrixTestZero m v hqv.right_pos⟩
  let x : P → Fin n → ℝ := fun u => u.1.val
  let y : P → Fin m → ℝ := fun u => u.2.val
  let f := gaussianTruncatedSup A x y
  have hE (u : P) : (∑ i, ∑ j, (A i j)^2*(x u j)^2*(y u i)^2) ≤ (σ:ℝ)^2 :=
    henergy _ u.1.property _ u.2.property
  have hlip : LipschitzWith σ f := gaussianTruncatedSup_lipschitz_of_energy A x y σ hE
  have he (z : GSpace (m*n)) : f z = matrixOperator p q (gaussianMatrix A z) := by
    have H (u : P) : (∑ ij : Fin m × Fin n, A ij.1 ij.2*x u ij.2*y u ij.1*z (finProdFinEquiv ij)) =
        massBilinear (gaussianMatrix A z) (x u) (y u) := by
      exact gaussianBilinear_eq A z (x u) (y u)
    dsimp [f,gaussianTruncatedSup]
    simp_rw [H]
    have hbd (u : P) : |massBilinear (gaussianMatrix A z) (x u) (y u)| ≤
        matrixOperator p q (gaussianMatrix A z) :=
      massBilinear_le_operator _ hp hqv _ _ u.1.property u.2.property
    apply le_antisymm
    · exact ciSup_le hbd
    · apply matrixOperator_le_of_massBilinear _ hp hqv
        (show 0 ≤ ⨆ u, |massBilinear (gaussianMatrix A z) (x u) (y u)| from
          (abs_nonneg _).trans (le_ciSup ⟨_,Set.forall_mem_range.mpr hbd⟩
            (matrixTestZero n p hp,matrixTestZero m v hqv.right_pos)))
      intro u w hu hw
      exact le_ciSup ⟨_,Set.forall_mem_range.mpr hbd⟩ (⟨u,hu⟩,⟨w,hw⟩)
  rw [show (fun z => matrixOperator p q (gaussianMatrix A z)) = f from funext (fun z => (he z).symm)]
  exact hlip

/-- The manuscript's weak-column norm gives exactly the needed Lipschitz
constant, for any positive upper bound W. -/
theorem rankedNear_weakColumn_lipschitz {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q W : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hW : 0 < W)
    (hweak : ∀ j, (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ W) :
    LipschitzWith ⟨W,hW.le⟩ (fun z => matrixOperator p q (gaussianMatrix A z)) := by
  have hq := hp.trans_le hpq
  apply rankedNear_operator_lipschitz A (by linarith : 0 < p)
    ((Real.holderConjugate_iff_eq_conjExponent hq).2 rfl)
  intro x hx y hy
  have H := matrix_weak_variance_manuscript A hp hpq hq2
    (L := 1/W^2) (by positivity) (fun j => by
      have he : Real.sqrt (1/(1/W^2)) = W := by
        rw [one_div,one_div,inv_inv,Real.sqrt_sq hW.le]
      rw [he]
      exact hweak j) x y hx hy
  rw [one_div,one_div,inv_inv] at H
  exact H

/-- Coordinatewise zeros cannot increase a positive weak-column norm. -/
theorem rankedNear_column_mono {m n : ℕ} (A B : Fin m → Fin n → ℝ)
    {s : ℝ} (hs : 0 < s) (hAB : ∀ i j, |B i j| ≤ |A i j|) (j : Fin n) :
    (∑ i, |B i j|^s)^(1/s) ≤ (∑ i, |A i j|^s)^(1/s) :=
  Real.rpow_le_rpow (by positivity) (Finset.sum_le_sum fun i _ =>
    Real.rpow_le_rpow (abs_nonneg _) (hAB i j) hs.le) (by positivity)

/-- The dyadic near-block Lipschitz bound with arbitrary K² bounds on bⱼ² cⱼ. -/
theorem rankedNear_dyadic_lipschitz {m n N : ℕ} (A : Fin m → Fin n → ℝ)
    (level : Fin n → Fin N) (c : Fin n → ℝ) (r : Fin m → ℝ)
    {p q K : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hK : 0 < K)
    (hc : ∀ j, (2:ℝ)^(level j).val ≤ c j)
    (hweak : ∀ j, ((∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))))^2*c j ≤ K^2)
    (k : Fin N) :
    LipschitzWith ⟨K/Real.sqrt ((2:ℝ)^k.val),by positivity⟩
      (fun z => matrixOperator p q (gaussianMatrix
        (fun i j => if level j=k then rankedBlock_nearPart A r (fun j=>(level j).val) (p/(p-1)) i j else 0) z)) := by
  have hq : 0 < q := by linarith
  have hs : 0 < 2*q/(2-q) := by positivity
  have hL : 0 < (2:ℝ)^k.val := by positivity
  let B : Fin m → Fin n → ℝ := fun i j => if level j=k then rankedBlock_nearPart A r (fun j=>(level j).val) (p/(p-1)) i j else 0
  change LipschitzWith _ (fun z => matrixOperator p q (gaussianMatrix B z))
  apply rankedNear_weakColumn_lipschitz B hp hpq hq2 (by positivity)
  intro j
  by_cases hj : level j=k
  · refine (rankedNear_column_mono A B hs (fun i j => ?_) j).trans ?_
    · unfold B rankedBlock_nearPart
      split <;> simp [abs_nonneg]
      split <;> simp [abs_nonneg]
    have H := weakNear_column_inv_sqrt
      (show 0 ≤ (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) by positivity)
      hL (by simpa [hj] using hc j) (hweak j)
    rwa [Real.sqrt_sq hK.le] at H
  · simp only [B,hj,if_false,abs_zero,Real.zero_rpow hs.ne',Finset.sum_const_zero,Real.zero_rpow (by positivity : (1/(2*q/(2-q))) ≠ 0)]
    positivity

/-- Sum on an embedding range reduces to the sum over the embedded coordinates. -/
theorem rankedNear_sum_embedding {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℝ) (hf : ∀ b, b ∉ Set.range e → f b = 0) :
    (∑ b, f b) = ∑ a, f (e a) := by
  classical
  rw [←Finset.sum_map Finset.univ e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  exact hf b (fun ⟨a,ha⟩ => hb (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,ha⟩))

/-- Zero rows and columns can be discarded before computing the operator norm. -/
theorem rankedNear_operator_compress_le {m n a b : ℕ}
    (A : Fin m → Fin n → ℝ) (ei : Fin a ↪ Fin m) (ej : Fin b ↪ Fin n)
    (hi : ∀ i j, i ∉ Set.range ei → A i j = 0)
    (hj : ∀ i j, j ∉ Set.range ej → A i j = 0)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    matrixOperator p q A ≤ matrixOperator p q (fun i j => A (ei i) (ej j)) := by
  classical
  let B : Fin a → Fin b → ℝ := fun i j => A (ei i) (ej j)
  apply rectangle_operator_le_output_bound A hp hq (matrixOperator_nonneg hp hq B)
  intro x hx
  let y : Fin b → ℝ := fun j => x (ej j)
  have hy : (∑ j, |y j|^p) ≤ 1 := by
    dsimp [y]
    rw [←Finset.sum_map Finset.univ ej (fun j=>|x j|^p)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => by positivity)).trans hx
  have he : (∑ i, |∑ j, A i j*x j|^q) = (∑ i, |∑ j, B i j*y j|^q) := by
    rw [rankedNear_sum_embedding ei (fun i => |∑ j, A i j*x j|^q) (fun i hi' => by simp [hi i _ hi',Real.zero_rpow hq.ne'])]
    apply Finset.sum_congr rfl
    intro i _
    rw [rankedNear_sum_embedding ej (fun j => A (ei i) j*x j) (fun j hj' => by simp [hj _ j hj'])]
  rw [he]
  have H := matrixOperator_global hp hq B y
  have hpow : (∑ j, |y j|^p)^(q/p) ≤ 1 := by
    simpa only [Real.one_rpow] using (Real.rpow_le_rpow (by positivity : 0 ≤ ∑ j, |y j|^p) hy (by positivity : 0 ≤ q/p))
  have H' : (∑ i, |∑ j, B i j*y j|^q) ≤ (matrixOperator p q B)^q := H.trans
    (mul_le_of_le_one_right (Real.rpow_nonneg (matrixOperator_nonneg hp hq B) _) hpow)
  have HH := Real.rpow_le_rpow (by positivity) H' (by positivity : 0 ≤ 1/q)
  rwa [←Real.rpow_mul (matrixOperator_nonneg hp hq B),mul_one_div_cancel hq.ne',Real.rpow_one] at HH

/-- Coordinate projection preserves the standard Gaussian law when its
coordinates are distinct. -/
theorem rankedNear_gaussian_project {d k : ℕ} (e : Fin k ↪ Fin d) :
    let P : GSpace d → GSpace k := fun z =>
      (EuclideanSpace.equiv (Fin k) ℝ).symm (fun l => z (e l))
    Measurable P ∧ (stdGaussianE d).map P = stdGaussianE k := by
  intro P
  letI : IsProbabilityMeasure (stdGaussianE d) := stdGaussianE_isProbabilityMeasure
  have hind := (stdGaussianE_coord_independent d).precomp e.injective
  have H := (iIndepFun_iff_map_fun_eq_pi_map (fun l : Fin k => by fun_prop)).mp hind
  simp_rw [stdGaussianE_coord_law] at H
  change (stdGaussianE d).map (fun z : GSpace d => fun l : Fin k => z (e l)) = stdGaussianPi k at H
  have hP : Measurable P := by dsimp [P]; fun_prop
  refine ⟨hP,?_⟩
  change (stdGaussianE d).map ((EuclideanSpace.equiv (Fin k) ℝ).symm ∘
    (fun z : GSpace d => fun l : Fin k => z (e l))) = _
  rw [←Measure.map_map (by fun_prop) (by fun_prop),H]
  rfl

/-- The integral of the ambient masked Gaussian operator is at most the
integral on the compressed nonzero rows and columns. -/
theorem rankedNear_gaussian_compress_le {m n a b : ℕ}
    (A : Fin m → Fin n → ℝ) (ei : Fin a ↪ Fin m) (ej : Fin b ↪ Fin n)
    (hi : ∀ i j, i ∉ Set.range ei → A i j = 0)
    (hj : ∀ i j, j ∉ Set.range ej → A i j = 0)
    {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) :
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
    ∫ z, matrixOperator p q (gaussianMatrix (fun i j => A (ei i) (ej j)) z) ∂stdGaussianE (a*b) := by
  have hq0 : 0 < q := by linarith
  let e : Fin (a*b) ↪ Fin (m*n) := ⟨fun k => finProdFinEquiv
    (ei (finProdFinEquiv.symm k).1,ej (finProdFinEquiv.symm k).2),by
      intro k l h
      have H := finProdFinEquiv.injective h
      apply finProdFinEquiv.symm.injective
      exact Prod.ext (ei.injective (congrArg Prod.fst H)) (ej.injective (congrArg Prod.snd H))⟩
  let P : GSpace (m*n) → GSpace (a*b) := fun z =>
    (EuclideanSpace.equiv (Fin (a*b)) ℝ).symm (fun l=>z (e l))
  obtain ⟨hP,hmap⟩ := rankedNear_gaussian_project e
  change Measurable P at hP
  change (stdGaussianE (m*n)).map P = stdGaussianE (a*b) at hmap
  let B : Fin a → Fin b → ℝ := fun i j => A (ei i) (ej j)
  let F := fun z => matrixOperator p q (gaussianMatrix B z)
  have hf := gaussianMatrix_operator_integrable B hp hq
  have hfP : Integrable (F ∘ P) (stdGaussianE (m*n)) := by
    apply Integrable.comp_measurable _ hP
    rwa [hmap]
  have hiA := gaussianMatrix_operator_integrable A hp hq
  refine (integral_mono hiA hfP (fun z=> ?_)).trans ?_
  · have H := rankedNear_operator_compress_le (gaussianMatrix A z) ei ej
      (fun i j h => by simp [gaussianMatrix,hi i j h])
      (fun i j h => by simp [gaussianMatrix,hj i j h]) hp hq0
    have he : (fun i j => gaussianMatrix A z (ei i) (ej j)) = gaussianMatrix B (P z) := by
      funext i j
      change A (ei i) (ej j)*z (finProdFinEquiv (ei i,ej j)) =
        A (ei i) (ej j)*z (e (finProdFinEquiv (i,j)))
      have hE : e (finProdFinEquiv (i,j)) = finProdFinEquiv (ei i,ej j) := by
        change finProdFinEquiv (ei (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1,
          ej (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = _
        rw [Equiv.symm_apply_apply]
      rw [hE]
    rw [he] at H
    exact H
  · have H := integral_map hP.aemeasurable (show AEStronglyMeasurable F ((stdGaussianE (m*n)).map P) by rw [hmap]; exact hf.aestronglyMeasurable)
    rw [hmap] at H
    exact H.ge

/-- Extension by zero preserves the finite power sum. -/
theorem rankedNear_extend_power {a m : ℕ} (e : Fin a ↪ Fin m) (x : Fin a → ℝ)
    {p : ℝ} (hp : 0 < p) :
    (∑ i, |Function.extend e x 0 i|^p) = ∑ j, |x j|^p := by
  rw [rankedNear_sum_embedding e (fun i=>|Function.extend e x 0 i|^p) (fun i hi => by
    rw [Function.extend_apply' (f := e) x (0 : Fin m → ℝ) i hi]
    simp [Real.zero_rpow hp.ne'])]
  simp_rw [e.injective.extend_apply]

/-- The two deterministic square-function quantities decrease under arbitrary
compression and coordinatewise contraction. -/
theorem rankedNear_square_compress_mono {m n a b : ℕ} (A : Fin m → Fin n → ℝ)
    (B : Fin a → Fin b → ℝ) (ei : Fin a ↪ Fin m) (ej : Fin b ↪ Fin n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hAB : ∀ i j, |B i j| ≤ |A (ei i) (ej j)|) :
    gridSquareFunctionSup p q B ≤ gridSquareFunctionSup p q A := by
  classical
  unfold gridSquareFunctionSup
  letI : Nonempty (MatrixTestBall b p) := ⟨matrixTestZero b p hp⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  let y : Fin n → ℝ := Function.extend ej x.val 0
  have hy : (∑ j, |y j|^p) ≤ 1 := by
    change (∑ j, |Function.extend ej x.val 0 j|^p) ≤ 1
    rw [rankedNear_extend_power ej x.val hp]
    exact x.property
  have hrow (i : Fin a) : rowSquare B x.val i ≤ rowSquare A y (ei i) := by
    unfold rowSquare
    apply Real.sqrt_le_sqrt
    rw [rankedNear_sum_embedding ej (fun j=> (A (ei i) j*y j)^2) (fun j hj=> by
      dsimp [y]; rw [Function.extend_apply' (f := ej) x.val (0 : Fin n → ℝ) j hj]; simp)]
    apply Finset.sum_le_sum
    intro j _
    rw [show y (ej j)=x.val j from ej.injective.extend_apply _ _ _]
    apply sq_le_sq.mpr
    simp_rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _)
  refine le_trans (Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Finset.sum_le_sum
      (fun i _ => Real.rpow_le_rpow (Real.sqrt_nonneg _) (hrow i) hq.le)) (by positivity)) ?_
  rw [←Finset.sum_map Finset.univ ei (fun i=>(rowSquare A y i)^q)]
  apply le_trans (Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _=>Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _=>Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (by positivity))
  exact le_csSup (gridSquareFunctionSup_bdd A hp hq) (Set.mem_range.mpr ⟨⟨y,hy⟩,rfl⟩)

/-- Compression and coordinatewise contraction reduce a single column norm. -/
theorem rankedNear_weak_compress_mono {m n a b : ℕ} (A : Fin m → Fin n → ℝ)
    (B : Fin a → Fin b → ℝ) (ei : Fin a ↪ Fin m) (ej : Fin b ↪ Fin n)
    {s : ℝ} (hs : 0 < s)
    (hAB : ∀ i j, |B i j| ≤ |A (ei i) (ej j)|) (j : Fin b) :
    (∑ i, |B i j|^s)^(1/s) ≤ (∑ i, |A i (ej j)|^s)^(1/s) := by
  refine Real.rpow_le_rpow (by positivity) ((Finset.sum_le_sum fun i _=>
    Real.rpow_le_rpow (abs_nonneg _) (hAB i j) hs.le).trans ?_) (by positivity)
  rw [←Finset.sum_map Finset.univ ei (fun i=> |A i (ej j)|^s)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

/-- Uniform Gaussian bound applied to the actual compressed block, rather than
the ambient dimension: a key dimension reduction for the near estimate. -/
theorem rankedNear_compressed_uniform {m n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (C : Fin m → Fin n → ℝ)
    (ei : Fin a ↪ Fin m) (ej : Fin b ↪ Fin n)
    (hi : ∀ i j, i ∉ Set.range ei → C i j = 0)
    (hj : ∀ i j, j ∉ Set.range ej → C i j = 0)
    (hAC : ∀ i j, |C i j| ≤ |A i j|)
    {p q K L : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hK : 0 < K) (hL : 1 ≤ L)
    (hD1 : gridSquareFunctionSup p q A ≤ 1)
    (hD2 : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j) ≤ 1)
    (hweak : ∀ j : Fin b, (∑ i, |A i (ej j)|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ K/Real.sqrt L)
    (hsize : (a:ℝ) ≤ Real.exp (16*L)) (hsize' : (b:ℝ) ≤ Real.exp (2*L)) :
    (∫ z, matrixOperator p q (gaussianMatrix C z) ∂stdGaussianE (m*n)) ≤
      gaussianUniformConstant*(p/(p-1))^(1/2+1/q)/(1-q/2)*(2+K*Real.sqrt 20) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have hL0 : 0 < L := by linarith
  have hs : 0 < 2*q/(2-q) := by positivity
  let B : Fin a → Fin b → ℝ := fun i j=> C (ei i) (ej j)
  have hD1' := (rankedNear_square_compress_mono A B ei ej hp0 hq0
    (fun i j=>hAC (ei i) (ej j))).trans hD1
  have hD2' := (rankedNear_square_compress_mono (fun j i=>A i j) (fun j i=>B i j)
    ej ei (show 0 < q/(q-1) by positivity) (show 0 < p/(p-1) by positivity)
    (fun j i=>hAC (ei i) (ej j))).trans hD2
  have hBweak : gridWeakColumnSup (2*q/(2-q)) B ≤ K/Real.sqrt L := by
    unfold gridWeakColumnSup
    letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    exact (rankedNear_weak_compress_mono A B ei ej hs (fun i j=>hAC (ei i) (ej j)) j).trans (hweak j)
  let D := Real.log (2*Real.exp 1*(a:ℝ)*(b:ℝ))
  have hD : D ≤ 20*L := by
    have H := weakNear_dimension_log ha hb hsize hsize'
    have Hlog : Real.log (2*Real.exp 1) ≤ 2 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp [D]
    linarith
  have hprod : gridWeakColumnSup (2*q/(2-q)) B * Real.sqrt D ≤ K*Real.sqrt 20 := by
    calc
      _ ≤ K/Real.sqrt L*Real.sqrt (20*L) :=
        mul_le_mul hBweak (Real.sqrt_le_sqrt hD) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 20)]
        field_simp
  have hscale : gridUniformScale p q D B ≤ 2+K*Real.sqrt 20 := by
    unfold gridUniformScale
    linarith
  refine (rankedNear_gaussian_compress_le C ei ej hi hj hp0 hq.le).trans
    ((gaussian_uniform_manuscript ha hb B hp hpq hq2).2.trans ?_)
  exact mul_le_mul_of_nonneg_left hscale (div_nonneg (mul_nonneg gaussianUniformConstant_nonneg (by positivity)) (by linarith))

/-- The near-rectangle mean follows from the logarithmic row/column weights
and the normalized square functions, on every nonempty rectangle. -/
theorem rankedNear_weighted_uniform {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (C : Fin m → Fin n → ℝ) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (μ : Fin m → ℝ) (ν : Fin n → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (hμmass : ∑ i, μ i ≤ 1) (hνmass : ∑ j, ν j ≤ 1)
    (hi : ∀ i j, i ∉ I → C i j = 0) (hj : ∀ i j, j ∉ J → C i j = 0)
    (hAC : ∀ i j, |C i j| ≤ |A i j|)
    {p q K L : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hK : 0 < K) (hL : 1 ≤ L)
    (hD1 : gridSquareFunctionSup p q A ≤ 1)
    (hD2 : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j) ≤ 1)
    (hweak : ∀ j, ((∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))))^2*weakLogWeight (ν j) ≤ K^2)
    (hrow : ∀ i ∈ I, weakLogWeight (μ i) < 16*L)
    (hcol : ∀ j ∈ J, L ≤ weakLogWeight (ν j) ∧ weakLogWeight (ν j) < 2*L) :
    (∫ z, matrixOperator p q (gaussianMatrix C z) ∂stdGaussianE (m*n)) ≤
      gaussianUniformConstant*(p/(p-1))^(1/2+1/q)/(1-q/2)*(2+K*Real.sqrt 20) := by
  classical
  let ei : Fin I.card ↪ Fin m := I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let ej : Fin J.card ↪ Fin n := J.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hIR (i : Fin m) : i ∈ I → i ∈ Set.range ei := fun hi => ⟨I.equivFin ⟨i,hi⟩,by simp [ei]⟩
  have hJR (j : Fin n) : j ∈ J → j ∈ Set.range ej := fun hj => ⟨J.equivFin ⟨j,hj⟩,by simp [ej]⟩
  have hImem (i : Fin I.card) : ei i ∈ I := (I.equivFin.symm i).property
  have hJmem (j : Fin J.card) : ej j ∈ J := (J.equivFin.symm j).property
  apply rankedNear_compressed_uniform (Finset.card_pos.mpr hI) (Finset.card_pos.mpr hJ) A C ei ej
    (fun i j h=>hi i j (fun h'=>h (hIR i h'))) (fun i j h=>hj i j (fun h'=>h (hJR j h')))
    hAC hp hpq hq2 hK hL hD1 hD2
  · intro j
    have H := weakNear_column_inv_sqrt
      (show 0 ≤ (∑ i, |A i (ej j)|^(2*q/(2-q)))^(1/(2*q/(2-q))) by positivity)
      (by linarith : 0 < L) (hcol _ (hJmem j)).1 (hweak (ej j))
    rwa [Real.sqrt_sq hK.le] at H
  · apply le_trans _ (weakLogWeight_sublevel_card μ hμ hμmass (16*L))
    exact_mod_cast (Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrow i hi⟩))
  · apply le_trans _ (weakLogWeight_sublevel_card ν hν hνmass (2*L))
    exact_mod_cast (Finset.card_le_card (fun j hj=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcol j hj).2⟩))

#print axioms rankedNear_operator_lipschitz
#print axioms rankedNear_weakColumn_lipschitz
#print axioms rankedNear_column_mono
#print axioms rankedNear_dyadic_lipschitz
#print axioms rankedNear_sum_embedding
#print axioms rankedNear_operator_compress_le
#print axioms rankedNear_gaussian_project
#print axioms rankedNear_gaussian_compress_le
#print axioms rankedNear_extend_power
#print axioms rankedNear_square_compress_mono
#print axioms rankedNear_weak_compress_mono
#print axioms rankedNear_compressed_uniform
#print axioms rankedNear_weighted_uniform
end
end APSS
