import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

noncomputable section
namespace IndexGeometry.AN10.ScalarK.Spec
open scoped ComplexOrder
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec
set_option maxHeartbeats 1000000

/-- The inverse of the rank isomorphism sends the rank of each projection
(in particular one) to its class via the ideal inclusion. -/
def rankIso : Prop :=
  ∃ (p : projectionMonoid.{0}) (r : scalarRank.{0}),
  letI := vMonoidWith p (ForcedUnitization ℂ)
  ∃ e : K0With p r ℂ ≃+ ℤ, ∀ (n : ℕ) (x : Mat ℂ n), Projection ℂ x →
    ∃ h : Projection (ForcedUnitization ℂ) (amplify (inclusion ℂ) x),
      (e.symm ((CStarMatrix.ofMatrix.symm x).rank : ℤ)).val = D01.Basics.Spec.gen p h

def logarithm : Prop :=
  ∀ (n : ℕ) (u : unitary (Mat ℂ n)), ∃ a : selfAdjoint (Mat ℂ n),
    selfAdjoint.expUnitary (A := Mat ℂ n) a = u

def trivialK1 : Prop := Subsingleton (K1 ℂ)

end IndexGeometry.AN10.ScalarK.Spec
