import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData
import Mathlib.Topology.Algebra.Group.Pointwise

/-! Pointwise self-convolution and its positive spectral measure. -/

noncomputable section

open MeasureTheory
open scoped CompactlySupported ComplexConjugate Pointwise

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

abbrev ConvolutionSquareType :=
  ∀ {G : Type u} [Group G] [MeasurableSpace G], Measure G → (G → ℂ) → G → ℂ

def convolutionSquareValue : ConvolutionSquareType.{u} :=
  fun μ h => convolutionIntegralValue μ h (involutionValue h)

def convolutionSquareContinuousCompactProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (h : C_c(G, ℂ)),
    Continuous (convolutionSquareValue μ h) ∧
      HasCompactSupport (convolutionSquareValue μ h) ∧
        tsupport (convolutionSquareValue μ h) ⊆ tsupport h * (tsupport h)⁻¹

def convolutionSquarePositiveDefiniteProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (h : C_c(G, ℂ)), isPositiveDefiniteValue (convolutionSquareValue μ h)

def convolutionSquareOneProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (h : C_c(G, ℂ)),
    convolutionSquareValue μ h 1 = ((∫ x, ‖h x‖ ^ 2 ∂μ : ℝ) : ℂ)

def fourierConvolutionSquareProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (h : C_c(G, ℂ)) (χ : PontryaginDual G),
    fourierIntegralValue μ (convolutionSquareValue μ h) χ =
      ((‖fourierIntegralValue μ h χ‖ ^ 2 : ℝ) : ℂ)

def convolutionSquareRepresentingMeasureProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (h : C_c(G, ℂ)), ∃ ν : Measure (PontryaginDual G), ∃ _ : IsFiniteMeasure ν,
    ν.Regular ∧ convolutionSquareValue μ h = inversePositiveValue ν ∧
      (ν Set.univ).toReal = (eLpNorm (h : G → ℂ) 2 μ).toReal ^ 2

def existsFourierConvolutionSquarePositiveProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (χ : PontryaginDual G), ∃ h : C_c(G, ℂ),
    0 < (fourierIntegralValue μ (convolutionSquareValue μ h) χ).re

end Specs.FourierAN06.LCA
