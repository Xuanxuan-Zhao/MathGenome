import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HilbertTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Projections

noncomputable section
namespace IndexGeometry.AN10.MatrixUnits.Spec
open Star.Spec Projections.Spec HilbertTensor Filter
open scoped Topology
universe u

def model : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isFactor H M →
    ∀ e, isMinimal H M e →
    let L := LinearMap.range e.toLinearMap
    ∃ (I : Type u) (v : I → Operator H) (U : Tensor (Scalar I) L ≃ₗᵢ[ℂ] H),
      (∀ i, v i ∈ M ∧ star (v i) * v i = e ∧ isProjection H M (v i * star (v i))) ∧
      Pairwise (fun i j => (v i * star (v i)) * (v j * star (v j)) = 0) ∧
      (∀ x : H, HasSum (fun i => (v i * star (v i)) x) x) ∧
      (∀ i (y : L), U (simple (delta i) y) = v i y) ∧
      ∀ x : Operator H, x ∈ M ↔ ∃ X : Operator (Scalar I),
        ∀ z, x (U z) = U (amp L X z)

end IndexGeometry.AN10.MatrixUnits.Spec
