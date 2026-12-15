import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Specs.OrdinaryV89.ApPhase

noncomputable section

abbrev cType := ℝ → ℝ

def cValue : cType := Real.cos

abbrev sType := ℝ → ℝ

def sValue : sType := Real.sin

abbrev aType := ℝ

def aValue : aType := Real.pi / 2

def ExponentialCoordinates : Prop :=
  ∀ t : ℝ,
    Complex.exp ((t : ℂ) * Complex.I) = (cValue t : ℂ) + (sValue t : ℂ) * Complex.I ∧
    HasDerivAt cValue (-sValue t) t ∧ HasDerivAt sValue (cValue t) t ∧
    cValue t ^ 2 + sValue t ^ 2 = 1

def CosineAtTwo : Prop := cValue 2 ≤ -(1 / 3 : ℝ)

def FirstPositiveZero : Prop :=
  0 < aValue ∧ cValue aValue = 0 ∧ (∀ t ∈ Set.Ioo 0 aValue, cValue t ≠ 0) ∧
    sValue aValue = 1 ∧ StrictMonoOn sValue (Set.Icc 0 aValue)

def QuarterTurn : Prop :=
  ∀ t : ℝ, cValue (t + aValue) = -sValue t ∧ sValue (t + aValue) = cValue t

def SineBounds : Prop :=
  ∀ t ∈ Set.Icc 0 aValue, t / aValue ≤ sValue t ∧ sValue t ≤ t

def CircleIdentification : Prop :=
  ∃ e : UnitAddCircle ≃ₜ Circle,
    (∀ x y : UnitAddCircle, e (x + y) = e x * e y) ∧
    ∀ t : ℝ, (e (t : UnitAddCircle) : ℂ) = LocalUniformity.additivePhase t ∧
      LocalUniformity.additivePhase t =
        Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

def NearestInteger : Prop :=
  ∀ t : ℝ, ‖(t : UnitAddCircle)‖ = |t - (round t : ℝ)| ∧
    ∀ n : ℤ, ‖(t : UnitAddCircle)‖ ≤ |t - (n : ℝ)|

def ChordBounds : Prop :=
  ∀ t : ℝ, 4 * ‖(t : UnitAddCircle)‖ ≤ ‖1 - LocalUniformity.additivePhase t‖ ∧
    ‖1 - LocalUniformity.additivePhase t‖ ≤ 2 * Real.pi * ‖(t : UnitAddCircle)‖

def IntegerEndpoints : Prop :=
  (∀ n : ℤ, LocalUniformity.additivePhase (n : ℝ) = 1 ∧
    ‖((n : ℝ) : UnitAddCircle)‖ = 0) ∧
  ∀ t : ℝ, LocalUniformity.additivePhase t = 1 ↔ ∃ n : ℤ, (n : ℝ) = t

end

end Specs.OrdinaryV89.ApPhase
