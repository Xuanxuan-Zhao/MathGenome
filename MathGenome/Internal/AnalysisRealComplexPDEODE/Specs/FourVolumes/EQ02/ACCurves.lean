import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

open Set MeasureTheory

noncomputable section
namespace FourVolumes.EQ02
universe u

/-- Test every compact segment, in either time direction. -/
def LocallyACOn {E : Type u} [PseudoMetricSpace E] (I : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ a b : ℝ, uIcc a b ⊆ I → AbsolutelyContinuousOnInterval x a b

/-- Measurability up to a null set of times on I. -/
def TimeAEMeasurable {E : Type u} [MeasurableSpace E] (I : Set ℝ) (g : ℝ → E) : Prop :=
  AEMeasurable g (volume.restrict I)

/-- One exceptional set for all states. Use B ×ˢ B for inequalities on pairs. -/
def AEForAllStates {E : Type u} (I : Set ℝ) (B : Set E) (P : ℝ → E → Prop) : Prop :=
  ∀ᵐ t ∂volume.restrict I, ∀ z ∈ B, P t z

def ACSolution {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  SolutionInterval I ∧ GraphIn U I x ∧ LocallyACOn I x ∧
    ∀ᵐ t ∂volume.restrict I, HasDerivAt x (f t (x t)) t

def ACIVP {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) (s : ℝ) (ξ : E) : Prop :=
  ACSolution U f I x ∧ BasedAt I x s ξ

/-- Use SameCurve for equality and TimeRestriction for a prescribed time domain. -/
def MaximalACSolution {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  ACSolution U f I x ∧
    ∀ J y, ACSolution U f J y → ExtendsCurve I x J y → J ⊆ I

namespace ACCurveTypes

def LocallyACOn := ∀ {E : Type u} [PseudoMetricSpace E], Set ℝ → (ℝ → E) → Prop

def TimeAEMeasurable := ∀ {E : Type u} [MeasurableSpace E], Set ℝ → (ℝ → E) → Prop

def AEForAllStates := ∀ {E : Type u}, Set ℝ → Set E → (ℝ → E → Prop) → Prop

def ACSolution := CurveTypes.ClassicalSolution.{u}
def ACIVP := CurveTypes.ClassicalIVP.{u}
def MaximalACSolution := CurveTypes.MaximalClassicalSolution.{u}

end ACCurveTypes
end FourVolumes.EQ02
