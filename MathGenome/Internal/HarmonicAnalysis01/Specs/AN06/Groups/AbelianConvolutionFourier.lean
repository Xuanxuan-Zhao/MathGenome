import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.AbelianConvolution
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.AbelianRiemannLebesgue

/-! Proposition 4.2 (AN06-D01-02) for the shared Haar convolution and Fourier transform. -/
namespace Specs.AN06.Groups.AbelianConvolutionFourier

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ComplexConjugate
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open AbelianConvolution (IsConvolutionAlgebra convolutionL1Value involutionL1Value)

universe u

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

/-- The algebra and its Fourier transform for a single Borel Haar measure. -/
structure HasConvolutionFourier {G : Type u} [TopologicalSpace G] [CommGroup G]
    (μ : @Measure G (borel G)) : Prop where
  convolutionAlgebra : IsConvolutionAlgebra μ (convolutionL1Value μ) (involutionL1Value μ)
  bounded_fourier (f : G →₁[μ] ℂ) :
    ∃ F : PontryaginDual G →ᵇ ℂ, (∀ χ, F χ = fourier μ f χ) ∧ ‖F‖ ≤ ‖f‖
  fourier_convolution (f g : G →₁[μ] ℂ) (χ : PontryaginDual G) :
    fourier μ (convolutionL1Value μ f g) χ = fourier μ f χ * fourier μ g χ
  fourier_involution (f : G →₁[μ] ℂ) (χ : PontryaginDual G) :
    fourier μ (involutionL1Value μ f) χ = conj (fourier μ f χ)
  isCompact_superlevel (f : G →₁[μ] ℂ) (ε : ℝ) (hε : 0 < ε) :
    IsCompact {χ : PontryaginDual G | ε ≤ ‖fourier μ f χ‖}
  vanishesAtInfinity (f : G →₁[μ] ℂ) :
    Tendsto (fourier μ f) (cocompact (PontryaginDual G)) (𝓝 0)
  locallyCompact_dual : LocallyCompactSpace (PontryaginDual G)

/-- The full proposition with the source's second countability and Haar hypotheses. -/
def convolutionFourier : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : @Measure G (borel G)), leftHaarValue μ → HasConvolutionFourier μ

end Specs.AN06.Groups.AbelianConvolutionFourier
