import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.GroupAlgebra

/-! Positivity of the convolution functional associated with a continuous positive-definite function. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Specs.FourierAN06.LCA

open _root_.Specs.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1)

universe u

def positiveDefinitePropertiesProp : Prop :=
  ∀ {G : Type u} [Group G] (b : G → ℂ), isPositiveDefiniteValue b →
    (b 1).im = 0 ∧ 0 ≤ (b 1).re ∧
      (∀ x, b x⁻¹ = conj (b x)) ∧ (∀ x, ‖b x‖ ≤ (b 1).re)

abbrev PositiveFunctionalType :=
  ∀ {G : Type u} [Inv G] [MeasurableSpace G] (μ : Measure G) (_b : G → ℂ), L1 μ → ℂ

/-- The functional on representatives of the native almost-everywhere classes. -/
def positiveFunctionalValue : PositiveFunctionalType.{u} :=
  fun μ b f => ∫ x, f x * b x⁻¹ ∂μ

section Haar

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The prescribed integral is complex linear and bounded by the value at the identity. -/
def positiveFunctionalContinuousLinearProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    (b : G → ℂ), Continuous b → isPositiveDefiniteValue b →
    ∃ Λ : L1 μ →L[ℂ] ℂ, (∀ f, Λ f = positiveFunctionalValue μ b f) ∧ ‖Λ‖ ≤ (b 1).re

def positiveConvolutionSquareProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (b : G → ℂ), Continuous b → isPositiveDefiniteValue b → ∀ f : L1 μ,
      let q := positiveFunctionalValue μ b (l1ConvolutionValue μ f (involutionL1Value μ f))
      q.im = 0 ∧ 0 ≤ q.re

def positiveConvolutionHermitianProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (b : G → ℂ), Continuous b → isPositiveDefiniteValue b → ∀ f g : L1 μ,
      positiveFunctionalValue μ b (l1ConvolutionValue μ f (involutionL1Value μ g)) =
        conj (positiveFunctionalValue μ b (l1ConvolutionValue μ g (involutionL1Value μ f)))

def positiveConvolutionCauchySchwarzProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (b : G → ℂ), Continuous b → isPositiveDefiniteValue b → ∀ f g : L1 μ,
      ‖positiveFunctionalValue μ b (l1ConvolutionValue μ f (involutionL1Value μ g))‖ ^ 2 ≤
        (positiveFunctionalValue μ b (l1ConvolutionValue μ f (involutionL1Value μ f))).re *
        (positiveFunctionalValue μ b (l1ConvolutionValue μ g (involutionL1Value μ g))).re

end Haar

local instance {G : Type u} [Group G] [TopologicalSpace G] :
    MeasurableSpace (PontryaginDual G) := dualBorelValue G

/-- Every finite positive measure on the dual has a positive-definite inverse transform. -/
def inversePositivePositiveDefiniteProp : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G]
    (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν],
    isPositiveDefiniteValue (inversePositiveValue ν)

end Specs.FourierAN06.LCA
