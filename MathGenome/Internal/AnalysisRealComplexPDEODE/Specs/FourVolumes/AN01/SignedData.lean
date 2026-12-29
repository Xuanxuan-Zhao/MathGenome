import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.VariationDefs
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

open Set MeasureTheory Filter
open scoped Topology

namespace Specs.FourVolumes.AN01

abbrev NBVType := (ℝ → ℝ) → Prop
def NBVValue : NBVType := fun H =>
  GloballyBVValue H ∧ (∀ x, ContinuousWithinAt H (Ici x) x) ∧ Tendsto H atBot (𝓝 0)

abbrev stieltjesMeasureType := (ℝ → ℝ) → SignedMeasure ℝ
noncomputable def stieltjesMeasureValue : stieltjesMeasureType :=
  D11.Ch12.ScalarStieltjesCorrespondence.stieltjesMeasure

abbrev compactNormalizationType := (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ
noncomputable def compactNormalizationValue : compactNormalizationType :=
  fun F a b x => F (max a (min b x)) - F a

abbrev dFType := (ℝ → ℝ) → ℝ → ℝ → SignedMeasure ℝ
noncomputable def dFValue : dFType :=
  fun F a b => stieltjesMeasureValue (compactNormalizationValue F a b)

abbrev SupportedOnIccType := SignedMeasure ℝ → ℝ → ℝ → Prop
def SupportedOnIccValue : SupportedOnIccType :=
  fun μ a b => μ.totalVariation (Icc a b)ᶜ = 0

abbrev IsCompactStieltjesType := (ℝ → ℝ) → ℝ → ℝ → SignedMeasure ℝ → Prop
def IsCompactStieltjesValue : IsCompactStieltjesType :=
  fun F a b μ => SupportedOnIccValue μ a b ∧ μ {a} = 0 ∧
    ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → μ (Ioc u v) = F v - F u

def totalVariation_finiteType : Prop :=
  ∀ μ : SignedMeasure ℝ, IsFiniteMeasure μ.totalVariation

def totalVariation_eq_variationType : Prop :=
  ∀ μ : SignedMeasure ℝ, μ.totalVariation = μ.variation

end Specs.FourVolumes.AN01
