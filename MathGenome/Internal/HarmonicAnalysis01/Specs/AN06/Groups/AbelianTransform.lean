import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CharacterData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.Haar
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The bounded continuous Haar Fourier transform and the left translation formula. -/

open MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate

namespace Specs.AN06.Groups.AbelianTransform

universe u

def continuous_fourier : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : Measure G) (f : G →₁[μ] ℂ),
    Continuous (fourier μ f)

def norm_fourier_apply_le : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (f : G →₁[μ] ℂ) (χ : PontryaginDual G),
    ‖fourier μ f χ‖ ≤ ‖f‖

def exists_boundedContinuous_fourier : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : Measure G) (f : G →₁[μ] ℂ),
    ∃ F : PontryaginDual G →ᵇ ℂ, (∀ χ, F χ = fourier μ f χ) ∧ ‖F‖ ≤ ‖f‖

section Borel

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

open Specs.D11.Ch21.HaarDefinition (leftHaarValue)

def fourierIntegral_translate_left : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ → ∀ (f : G → ℂ) (y : G) (χ : PontryaginDual G),
      fourierIntegral μ (fun x => f (y⁻¹ * x)) χ = conj (χ y : ℂ) * fourierIntegral μ f χ

def exists_fourier_translate_left : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ → ∀ (f : G →₁[μ] ℂ) (y : G),
      ∃ g : G →₁[μ] ℂ, ((g : G → ℂ) =ᵐ[μ] fun x => f (y⁻¹ * x)) ∧
        ∀ χ : PontryaginDual G, fourier μ g χ = conj (χ y : ℂ) * fourier μ f χ

end Borel

end Specs.AN06.Groups.AbelianTransform
