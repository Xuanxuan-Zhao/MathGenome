import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

def IsWeightType := ∀ {d : ℕ}, (Point d → ℝ) → Prop

def isWeightValue : IsWeightType :=
  fun {d} w =>
    0 < d ∧ LocallyIntegrable w volume ∧ ∀ᵐ x ∂volume, 0 < w x

def WeightMeasureType := ∀ {d : ℕ}, (Point d → ℝ) → Measure (Point d)

noncomputable def weightMeasureValue : WeightMeasureType :=
  fun w => volume.withDensity (fun x => ENNReal.ofReal (w x))

def WeightAverageType := ∀ {d : ℕ}, (Point d → ℝ) → CubeValue d → ℝ≥0∞

noncomputable def weightAverageValue : WeightAverageType :=
  fun w Q =>
    (∫⁻ x in cubeSetValue Q, ENNReal.ofReal (w x)) / volume (cubeSetValue Q)

def HolderConjugateType := ℝ → ℝ

noncomputable def holderConjugateValue : HolderConjugateType :=
  fun p => p / (p - 1)

def DualWeightType := ∀ {d : ℕ}, ℝ → (Point d → ℝ) → Point d → ℝ

noncomputable def dualWeightValue : DualWeightType :=
  fun p w x => w x ^ (-(1 / (p - 1)))

def CubeEssInfType := ∀ {d : ℕ}, (Point d → ℝ) → CubeValue d → ℝ≥0∞

noncomputable def cubeEssInfValue : CubeEssInfType :=
  fun w Q => essInf (fun x => ENNReal.ofReal (w x)) (volume.restrict (cubeSetValue Q))

def A1CharacteristicType := ∀ {d : ℕ}, (Point d → ℝ) → ℝ≥0∞

noncomputable def a1CharacteristicValue : A1CharacteristicType :=
  fun w => ⨆ Q, weightAverageValue w Q / cubeEssInfValue w Q

def ApCharacteristicType := ∀ {d : ℕ}, ℝ → (Point d → ℝ) → ℝ≥0∞

noncomputable def apCharacteristicValue : ApCharacteristicType :=
  fun p w =>
    if p = 1 then a1CharacteristicValue w
    else ⨆ Q, weightAverageValue w Q * (weightAverageValue (dualWeightValue p w) Q) ^ (p - 1)

def IsApType := ∀ {d : ℕ}, ℝ → (Point d → ℝ) → Prop

noncomputable def isApValue : IsApType :=
  fun p w => 1 ≤ p ∧ isWeightValue w ∧ apCharacteristicValue p w < ⊤

def WeightedLpNormType :=
  ∀ {d : ℕ} {F : Type*} [ENorm F] [TopologicalSpace F],
    ℝ → (Point d → ℝ) → (Point d → F) → ℝ≥0∞

noncomputable def weightedLpNormValue : WeightedLpNormType :=
  fun p w f => eLpNorm f (ENNReal.ofReal p) (weightMeasureValue w)

def WeightedWeakLpNormType :=
  ∀ {d : ℕ} {F : Type*} [ENorm F], ℝ → (Point d → ℝ) → (Point d → F) → ℝ≥0∞

noncomputable def weightedWeakLpNormValue : WeightedWeakLpNormType :=
  fun p w f =>
    ⨆ (t : ℝ) (_ : 0 < t),
      ENNReal.ofReal t * (weightMeasureValue w {x | ENNReal.ofReal t < ‖f x‖ₑ}) ^ (1 / p)

/-- The endpoint characteristic gives the least uniform finite constant, when one exists. -/
def A1CharacteristicLe : Prop :=
  ∀ {d : ℕ} (w : Point d → ℝ), isWeightValue w →
    ∀ C : ℝ≥0∞, C < ⊤ →
      (a1CharacteristicValue w ≤ C ↔
        ∀ Q : CubeValue d, weightAverageValue w Q ≤ C * cubeEssInfValue w Q)

/-- A finite characteristic for p > 1 forces the dual function to be a weight. -/
def IsWeightDualWeight : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, 1 < p → isApValue p w →
    isWeightValue (dualWeightValue p w)

end Specs.AN06.Weighted
