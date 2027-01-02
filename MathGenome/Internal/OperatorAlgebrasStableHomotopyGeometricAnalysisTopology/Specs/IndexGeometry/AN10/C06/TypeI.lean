import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MatrixUnits
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.NormalImage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.TypeSplitting

namespace IndexGeometry.AN10.C06.Spec
open Star.Spec Projections.Spec HilbertTensor
universe u

def typeIModel : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isFactor H M → isTypeI H M →
    ∃ (I L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (U : Tensor (Scalar I) L ≃ₗᵢ[ℂ] H)
      (e : M ≃⋆ₐ[ℂ] (⊤ : StarSubalgebra ℂ (Operator (Scalar I)))),
      C05.Spec.isNormal H (Scalar I) M ⊤ e.toAlgEquiv.toLinearEquiv.toLinearMap ∧
      C05.Spec.isNormal (Scalar I) H ⊤ M e.symm.toAlgEquiv.toLinearEquiv.toLinearMap ∧
      ∀ (x : M) z, x.val (U z) = U (amp L (e x).val z)

def projectionDimension : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (p q : Operator K), isProjection K ⊤ p → isProjection K ⊤ q →
    ∀ (I J : Type u) (_ : HilbertBasis I ℂ (LinearMap.range p.toLinearMap))
      (_ : HilbertBasis J ℂ (LinearMap.range q.toLinearMap)),
    (equivalent K ⊤ p q ↔ Cardinal.mk I = Cardinal.mk J) ∧
    (subequivalent K ⊤ p q ↔ Cardinal.mk I ≤ Cardinal.mk J)

def finiteProjection : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (p : Operator K), isProjection K ⊤ p →
    (isFinite K ⊤ p ↔ FiniteDimensional ℂ (LinearMap.range p.toLinearMap))

end IndexGeometry.AN10.C06.Spec
