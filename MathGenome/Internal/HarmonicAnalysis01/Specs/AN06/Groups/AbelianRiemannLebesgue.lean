import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.AbelianTransform

/-! Compact Fourier superlevel sets and vanishing at infinity for Proposition 4.2. -/

open MeasureTheory Filter Topology
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)

namespace Specs.AN06.Groups.AbelianRiemannLebesgue

universe u

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

def isCompact_fourier_superlevel : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : @Measure G (borel G)), leftHaarValue μ →
    ∀ (f : G →₁[μ] ℂ) (ε : ℝ), 0 < ε →
      IsCompact {χ : PontryaginDual G | ε ≤ ‖fourier μ f χ‖}

def fourier_vanishesAtInfinity : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : @Measure G (borel G)), leftHaarValue μ →
    ∀ f : G →₁[μ] ℂ, Tendsto (fourier μ f) (cocompact (PontryaginDual G)) (𝓝 0)

def locallyCompact_characterGroup : Prop :=
  ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G],
    LocallyCompactSpace (PontryaginDual G)

end Specs.AN06.Groups.AbelianRiemannLebesgue
