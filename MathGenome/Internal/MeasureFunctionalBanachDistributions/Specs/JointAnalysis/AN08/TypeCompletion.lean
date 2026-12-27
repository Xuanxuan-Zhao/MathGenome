import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_DEF
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.NormedSpace

open UniformSpace
open scoped ENNReal
namespace Specs.JointAnalysis.AN08.TypeCompletion
open Rademacher
universe u

def hasTypeCompletion : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p T : ℝ),
    hasType X p T ↔
      hasType (Completion X) p T

def hasCotypeCompletion : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ≥0∞) (C : ℝ),
    hasCotype X q C ↔
      hasCotype (Completion X) q C

def hasTypeBidualCompletion : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p T : ℝ),
    hasType ((X →L[ℝ] ℝ) →L[ℝ] ℝ) p T ↔
      hasType (((Completion X) →L[ℝ] ℝ) →L[ℝ] ℝ) p T

def hasCotypeBidualCompletion : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ≥0∞) (C : ℝ),
    hasCotype ((X →L[ℝ] ℝ) →L[ℝ] ℝ) q C ↔
      hasCotype (((Completion X) →L[ℝ] ℝ) →L[ℝ] ℝ) q C

end Specs.JointAnalysis.AN08.TypeCompletion
