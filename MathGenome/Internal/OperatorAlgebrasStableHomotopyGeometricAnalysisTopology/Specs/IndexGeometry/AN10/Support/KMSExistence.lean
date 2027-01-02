import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Tomita
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.KmsDef

namespace IndexGeometry.AN10.D03.Spec
open Modular.Spec Star.Spec
universe u

def kmsExistence : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H) (h : Setting H M Ω)
    (φ : M →L[ℂ] ℂ), (∀ a, φ a = phi H M Ω a) →
    ∀ σ, modularGroup H M σ → implementsModular H M Ω σ → IsUpperKMS H M h.1 φ σ

end IndexGeometry.AN10.D03.Spec
