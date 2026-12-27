import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_BM_DEF
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace JointAnalysis.AN08.BM.Spec

def cubeUpperType : Prop :=
  ∀ {n k : ℕ} (E : Submodule ℝ (Fin n → ℝ)) {D : ℝ},
    1 ≤ k → Module.finrank ℝ E = k →
    distanceValue ℝ E (EuclideanSpace ℝ (Fin k)) ≤ D →
    (k : ℝ) ≤ 2 * D ^ 2 * Real.log (2 * (n : ℝ))

end JointAnalysis.AN08.BM.Spec
