import FarmerJohnson.IntegralDerivativeMatrix

/-! The derivative of the actual Euclidean map Q∘F∘R has the exact
matrix trace appearing in the finite Grothendieck reduction. -/
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
open GrothTrace
noncomputable section
variable {S : Type*} [Fintype S] {d : ℕ}

def graphQCLM (v : S → Fin d → ℝ) (δ : ℝ) : GraphTarget v δ →L[ℝ] L2Vec d :=
  (ContinuousLinearMap.snd ℝ _ _).comp (LinearMap.range (graphLinear v δ)).subtypeL

theorem graphQCLM_eq (v : S → Fin d → ℝ) (δ : ℝ) (z : GraphTarget v δ) :
    graphQCLM v δ z = graphQ v δ z := rfl

theorem graphQCLM_coordinates (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (z : GraphTarget v δ) (k : Fin d) :
    graphQCLM v δ z k = ∑ i, graphCoeffCLM v δ z i * v i k := by
  rcases z with ⟨z,hz⟩
  obtain ⟨a,rfl⟩ := hz
  change (∑ i, a i * v i k) = ∑ i, ((δ/2)⁻¹*(δ/2*a i))*v i k
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

def signRLinear (d : ℕ) : L2Vec d →ₗ[ℝ] (SignCube d → ℝ) where
  toFun x r := ∑ k, signBit (r k)*x k
  map_add' x y := by
    funext r
    simp [mul_add,Finset.sum_add_distrib,PiLp.add_apply]
  map_smul' c x := by
    funext r
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Pi.smul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

def signRCLM (d : ℕ) : L2Vec d →L[ℝ] (SignCube d → ℝ) :=
  LinearMap.toContinuousLinearMap (signRLinear d)

theorem signRCLM_apply (x : L2Vec d) (r : SignCube d) :
    signRCLM d x r = ∑ k, signBit (r k)*x k := rfl

theorem signRCLM_eq_embedding (x : L2Vec d) : signRCLM d x = signEmbedding (fun k => x k) := rfl

theorem signRCLM_basis (k : Fin d) (r : SignCube d) :
    signRCLM d (EuclideanSpace.single k (1:ℝ)) r = signBit (r k) := by
  rw [signRCLM_apply]
  simp [EuclideanSpace.single_apply,mul_ite]

def graphDerivative (v : S → Fin d → ℝ) (δ : ℝ)
    (A : (SignCube d → ℝ) →L[ℝ] GraphTarget v δ) : L2Vec d →L[ℝ] L2Vec d :=
  (graphQCLM v δ).comp (A.comp (signRCLM d))

theorem graphDerivative_toMatrix (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (A : (SignCube d → ℝ) →L[ℝ] GraphTarget v δ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (graphDerivative v δ A).toLinearMap =
      columnMatrix v * derivativeMatrix v δ A * signMatrix d := by
  ext k l
  rw [LinearMap.toMatrix_apply]
  change ((EuclideanSpace.basisFun (Fin d) ℝ).repr
    (graphQCLM v δ (A (signRCLM d ((EuclideanSpace.basisFun (Fin d) ℝ) l)))) k) = _
  rw [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,graphQCLM_coordinates v δ hδ]
  have h (i : S) : graphCoeffCLM v δ (A (signRCLM d (EuclideanSpace.single l 1))) i =
      rowApply (derivativeMatrix v δ A) (signRCLM d (EuclideanSpace.single l 1)) i :=
    (coeffMatrix_rowApply ((graphCoeffCLM v δ).comp A) _ i).symm
  simp_rw [h,rowApply,signRCLM_basis,Finset.sum_mul]
  rw [Matrix.mul_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [columnMatrix,signMatrix]
  ring

theorem graphDerivative_trace (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (A : (SignCube d → ℝ) →L[ℝ] GraphTarget v δ) :
    LinearMap.trace ℝ (L2Vec d) (graphDerivative v δ A).toLinearMap =
      Matrix.trace (columnMatrix v * derivativeMatrix v δ A * signMatrix d) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    graphDerivative_toMatrix v δ hδ]

def euclideanCompose (v : S → Fin d → ℝ) (δ : ℝ)
    (F : (SignCube d → ℝ) → GraphTarget v δ) : L2Vec d → L2Vec d :=
  graphQCLM v δ ∘ F ∘ signRCLM d

theorem euclideanCompose_fderiv (v : S → Fin d → ℝ) (δ : ℝ)
    (F : (SignCube d → ℝ) → GraphTarget v δ) (x : L2Vec d)
    (hF : DifferentiableAt ℝ F (signRCLM d x)) :
    fderiv ℝ (euclideanCompose v δ F) x = graphDerivative v δ (fderiv ℝ F (signRCLM d x)) := by
  exact ((graphQCLM v δ).hasFDerivAt.comp x
    (hF.hasFDerivAt.comp x (signRCLM d).hasFDerivAt)).fderiv

/-- The actual trace of the Fréchet derivative of Q∘F∘R is bounded
by the manuscript expression, given the explicit Grothendieck input. -/
theorem euclideanCompose_trace_bound (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (F : (SignCube d → ℝ) → GraphTarget v δ) (L : NNReal) (hLip : LipschitzWith L F)
    (x : L2Vec d) (hF : DifferentiableAt ℝ F (signRCLM d x))
    (K : ℝ) (hK0 : 0 ≤ K) (hK : FiniteGrothendieckBound K S (SignCube d) d)
    (hd : 0 < d) (hv : ∀ i, euclideanSq (v i) ≤ 1) :
    |LinearMap.trace ℝ (L2Vec d) (fderiv ℝ (euclideanCompose v δ F) x).toLinearMap| ≤
      2*K*(L:ℝ)*Real.sqrt d/δ := by
  rw [euclideanCompose_fderiv v δ F x hF,graphDerivative_trace v δ hδ]
  exact groth_trace_bound_derivative K L δ hK0 hK hd _ v hv
    (fderiv_matrix_norm_bound v δ hδ F L hLip (signRCLM d x))

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.graphQCLM_eq
#print axioms FarmerJohnson.IntegralBlock.graphQCLM_coordinates
#print axioms FarmerJohnson.IntegralBlock.signRCLM_apply
#print axioms FarmerJohnson.IntegralBlock.signRCLM_eq_embedding
#print axioms FarmerJohnson.IntegralBlock.signRCLM_basis
#print axioms FarmerJohnson.IntegralBlock.graphDerivative_toMatrix
#print axioms FarmerJohnson.IntegralBlock.graphDerivative_trace
#print axioms FarmerJohnson.IntegralBlock.euclideanCompose_fderiv
#print axioms FarmerJohnson.IntegralBlock.euclideanCompose_trace_bound
