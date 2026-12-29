import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.VariationDefs
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedData

open Set MeasureTheory

namespace FourVolumes.AN01

/-- Global BV, right continuity everywhere and limit zero at minus infinity. -/
abbrev NBV (H : ℝ → ℝ) : Prop :=
  D11.Ch12.ScalarStieltjesCorrespondence.NBV H

/-- The line construction, used for normalized functions satisfying NBV. -/
noncomputable abbrev stieltjesMeasure (H : ℝ → ℝ) : SignedMeasure ℝ :=
  D11.Ch12.ScalarStieltjesCorrespondence.stieltjesMeasure H

/-- Constant extension of the increment from the left endpoint for a < b. -/
noncomputable abbrev compactNormalization (F : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ :=
  D11.Ch12.NormalizedStieltjes.compactNormalization F a b

/-- The signed measure on the line associated to the normalized extension.
The compact correspondence applies for a < b and BV, right-continuous data. -/
noncomputable def dF (F : ℝ → ℝ) (a b : ℝ) : SignedMeasure ℝ :=
  stieltjesMeasure (compactNormalization F a b)

/-- A zero extension of a signed measure on the closed interval. -/
def SupportedOnIcc (μ : SignedMeasure ℝ) (a b : ℝ) : Prop :=
  μ.totalVariation (Icc a b)ᶜ = 0

/-- The compact increment conditions exclude mass at a and retain a possible jump at b. -/
def IsCompactStieltjes (F : ℝ → ℝ) (a b : ℝ) (μ : SignedMeasure ℝ) : Prop :=
  SupportedOnIcc μ a b ∧ μ {a} = 0 ∧
    ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → μ (Ioc u v) = F v - F u

theorem totalVariation_finite (μ : SignedMeasure ℝ) : IsFiniteMeasure μ.totalVariation :=
  inferInstance

theorem totalVariation_eq_variation (μ : SignedMeasure ℝ) :
    μ.totalVariation = μ.variation :=
  SignedMeasure.totalVariation_eq_variation μ

end FourVolumes.AN01
