import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MatrixStates
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

namespace IndexGeometry.AN10.C03.Examples.Spec
open States.Spec
universe u

def matrices : Prop :=
  MatrixStates.Spec.classification ∧ MatrixStates.Spec.realization ∧
  MatrixStates.Spec.purity ∧ MatrixStates.Spec.model.{u}

def evaluations : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (φ : C(X, ℂ) →L[ℂ] ℂ), IsPureState _ φ ↔ ∃ x : X, φ = ContinuousMap.evalCLM ℂ x

end IndexGeometry.AN10.C03.Examples.Spec
