import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VarifoldData
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory
namespace A056

variable {N m : ℕ} {U : Set (E N)}

/-- Use the zero extension of a compactly supported C¹ field on the open U. -/
abbrev VariationTest (U : Set (E N)) :=
  {X : E N → E N // ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ U}

def tangentialDiv (S : G N m) (X : E N → E N) (x : E N) : ℝ :=
  LinearMap.trace ℝ (E N) (S.val.comp (fderiv ℝ X x)).toLinearMap

namespace Varifold
variable (V : Varifold U m)

def firstVariation (X : VariationTest U) : ℝ :=
  ∫ z, tangentialDiv z.2 X.val z.1.val ∂V.val

def Stationary : Prop := ∀ X, V.firstVariation X = 0

/-- Test each local representative on fields supported inside its domain. -/
def HasFirstVariation (ν : LocalVectorMeasure U (E N)) : Prop :=
  ∀ (X : VariationTest U) (W : RCOpen U), Subtype.val ⁻¹' tsupport X.val ⊆ W.val →
    V.firstVariation X = ∫ᵛ x, X.val x.val ∂[innerSL ℝ; ν.val W]

def LocallyBoundedFirstVariation : Prop :=
  ∃ ν, V.HasFirstVariation ν

/-- Relational notation for |δV|, retaining the local representative as a witness. -/
def HasFirstVariationNorm (σ : Measure U) : Prop :=
  ∃ ν, V.HasFirstVariation ν ∧ σ = ν.variation

/-- The radial identity uses δV = -λ without absolute continuity. -/
def HasNegativeFirstVariation (lam : LocalVectorMeasure U (E N)) : Prop :=
  ∀ (X : VariationTest U) (W : RCOpen U), Subtype.val ⁻¹' tsupport X.val ⊆ W.val →
    V.firstVariation X = -(∫ᵛ x, X.val x.val ∂[innerSL ℝ; lam.val W])

/-- Equality on all Borel sets of each restriction excludes any singular term. -/
def HasGeneralizedMeanCurvature (H : U → E N) : Prop :=
  LocallyIntegrable H V.weight ∧ ∃ ν, V.HasFirstVariation ν ∧
    ∀ (W : RCOpen U) (s : Set U), MeasurableSet s →
      ν.val W s = -(∫ x in s ∩ W.val, H x ∂V.weight)

end Varifold

namespace FirstVariationDataSpec
def VariationTestType := ∀ {N : ℕ}, Set (E N) → Type
def VariationTestValue : VariationTestType := @A056.VariationTest

def tangentialDivType := ∀ {N m : ℕ}, G N m → (E N → E N) → E N → ℝ
def tangentialDivValue : tangentialDivType := @A056.tangentialDiv

def firstVariationType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → VariationTest U → ℝ
def firstVariationValue : firstVariationType := @A056.Varifold.firstVariation

def StationaryType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Prop
def StationaryValue : StationaryType := @A056.Varifold.Stationary

def HasFirstVariationType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → LocalVectorMeasure U (E N) → Prop
def HasFirstVariationValue : HasFirstVariationType := @A056.Varifold.HasFirstVariation

def LocallyBoundedFirstVariationType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Prop
def LocallyBoundedFirstVariationValue : LocallyBoundedFirstVariationType := @A056.Varifold.LocallyBoundedFirstVariation

def HasFirstVariationNormType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Measure U → Prop
def HasFirstVariationNormValue : HasFirstVariationNormType := @A056.Varifold.HasFirstVariationNorm

def HasNegativeFirstVariationType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → LocalVectorMeasure U (E N) → Prop
def HasNegativeFirstVariationValue : HasNegativeFirstVariationType := @A056.Varifold.HasNegativeFirstVariation

def HasGeneralizedMeanCurvatureType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → (U → E N) → Prop
def HasGeneralizedMeanCurvatureValue : HasGeneralizedMeanCurvatureType := @A056.Varifold.HasGeneralizedMeanCurvature

def firstVariation_zero_dim : Prop :=
  ∀ {N : ℕ} {U : Set (E N)} (V : Varifold U 0) (X : VariationTest U),
    V.firstVariation X = 0

end FirstVariationDataSpec
end A056
