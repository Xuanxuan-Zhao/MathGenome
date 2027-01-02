import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.GaussLimit

namespace IndexGeometry.TOP08.Expected
open Matrix

/-- In a lattice basis, including the empty basis, unimodularity says that
the integral determinant is a unit. Signature is computed over the reals. -/
def evenUnimodularSignature : Prop :=
  ∀ {n : ℕ} (A : Gauss.Mat n), A.IsSymm → IsUnit A.det →
    (∀ x : Fin n → ℤ, Even (x ⬝ᵥ A *ᵥ x)) →
    (8 : ℤ) ∣ signature (Gauss.realMat A).toBilin'

end IndexGeometry.TOP08.Expected
