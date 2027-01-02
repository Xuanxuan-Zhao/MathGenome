import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.QuadraticAlgebra
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Signature
import Mathlib.LinearAlgebra.Matrix.BilinearForm

noncomputable section
namespace IndexGeometry.TOP08.IntegralSurgery
open Quadratic

abbrev aug : Lambda Unit ≃+* ℤ := MonoidAlgebra.uniqueRingEquiv Unit

def matrix {r n : ℕ} (F : SimpleForm Unit (2*r) n) :=
  (gram F.val).map aug

/-- Dimension 4r has middle degree 2r. Identify the trivial group ring
with the integers in the specified simple basis. -/
def dividedSignatureSpec : Prop :=
  ∀ r : ℕ, ∃ e : Quadratic.Even Unit (2*r) ≃+ ℤ,
    ∀ {n : ℕ} (F : SimpleForm Unit (2*r) n),
      8 * e (classOf F) = integralSignature (matrix F).toBilin'

end IndexGeometry.TOP08.IntegralSurgery
