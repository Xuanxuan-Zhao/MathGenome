import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TypeFinite
import Mathlib.Analysis.Normed.Group.Quotient

namespace Specs.JointAnalysis.AN08.Transfer
open Rademacher
open scoped ENNReal
universe u v

def typeTransfer : Prop := typeFiniteType.{u,v}
def cotypeTransfer : Prop := cotypeFiniteType.{u,v}

def typeBidual : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p T : ℝ),
    hasType X p T ↔ hasType ((X →L[ℝ] ℝ) →L[ℝ] ℝ) p T

def cotypeBidual : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ≥0∞) (C : ℝ),
    hasCotype X q C ↔ hasCotype ((X →L[ℝ] ℝ) →L[ℝ] ℝ) q C

def typeQuotient : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : Submodule ℝ X) [IsClosed (S : Set X)] {p T : ℝ},
    hasType X p T → hasType (X ⧸ S) p T

end Specs.JointAnalysis.AN08.Transfer
