import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.GlobalHilbert
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_DEF
import Mathlib.Analysis.Real.Pi.Bounds

open Specs.JointAnalysis.AN08.Rademacher
namespace JointAnalysis.AN08.KwapienSpec
universe u

def normBound : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T C : ℝ}, hasType X 2 T → hasCotype X 2 C →
    ∃ b : InnerProductSpace.Core ℝ X, HilbertBounds (Real.sqrt (Real.pi / 2) * T * C) b ∧
      @CompleteSpace X b.toNormedAddCommGroup.toMetricSpace.toUniformSpace

def criterion : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℝ] H)) ↔
    ∃ T C : ℝ, hasType X 2 T ∧ hasCotype X 2 C

end JointAnalysis.AN08.KwapienSpec
