import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_03
import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction

open Set Filter D12Complex D12Complex.LocalQuotientsArithmetic
open scoped Topology
namespace FourVolumeAnalysis.Nevanlinna.Expected
namespace Bridge

def finiteFiber : Prop := ∀ (F : Map) (a : RiemannSphere),
    NonconstantMap F ∨ (NonzeroMap F ∧ (a = sphereInfty ∨ a = sphereFinite 0)) →
    (∀ z, F z = a → 0 < multiplicity F a z) ∧
    ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ F z = a}.Finite

def leadingFactor : Prop := ∀ F : {F : Map // NonzeroMap F},
    leading F ≠ 0 ∧ ∃ (n : ℤ) (u : ℂ → ℂ), order F.val 0 = n ∧ AnalyticAt ℂ u 0 ∧
      u 0 = leading F ∧ scalarFinitePart F.val =ᶠ[𝓝[≠] 0] fun z => z ^ n * u z

def boundary : Prop := integrable_type ∧ proximity_zero_type ∧ weight_boundary_type ∧
    ∀ F : Map, ScalarMeromorphicOn univ F → ∀ r : ℝ, 1 ≤ r → ∀ h : ℂ → ℝ,
      (fun z => Real.posLog ‖scalarFinitePart F z‖) =ᶠ[codiscreteWithin (Metric.sphere 0 |r|)] h →
      CircleIntegrable h 0 r ∧ Real.circleAverage h 0 r = proximity F r

def counts : Prop := ∀ F : Map, ScalarMeromorphicOn univ F → ∀ r : ℝ, 1 ≤ r →
    counting F sphereInfty r = ValueDistribution.logCounting (scalarFinitePart F) ⊤ r ∧
    (∀ a : ℂ, counting F (sphereFinite a) r =
      ValueDistribution.logCounting (scalarFinitePart F) (a : WithTop ℂ) r) ∧
    characteristic F r = ValueDistribution.characteristic (scalarFinitePart F) ⊤ r

def representatives : Prop := ∀ (F : Map) (f : ℂ → ℂ),
    (∀ z, scalarFinitePart F =ᶠ[𝓝[≠] z] f) → ∀ r : ℝ, 1 ≤ r →
    ValueDistribution.logCounting (scalarFinitePart F) = ValueDistribution.logCounting f ∧
    proximity F r = ValueDistribution.proximity f ⊤ r ∧
    ValueDistribution.characteristic (scalarFinitePart F) ⊤ r =
      ValueDistribution.characteristic f ⊤ r

def reciprocal : Prop := ∀ F : Map, ScalarMeromorphicOn univ F →
    ∀ z, scalarFinitePart (meromorphicInv F) =ᶠ[𝓝[≠] z] (scalarFinitePart F)⁻¹

/-- Includes all Möbius postcompositions, applied at the filled sphere values. -/
def postcompose : Prop := ∀ (F : Map) (f : ℂ → ℂ), ScalarMeromorphicOn univ F →
    (∀ z, scalarFinitePart F =ᶠ[𝓝[≠] z] f) → ∀ L : RiemannSphere → RiemannSphere,
    counting (L ∘ F) = counting (L ∘ fill f) ∧
    reducedCounting (L ∘ F) = reducedCounting (L ∘ fill f) ∧
    proximity (L ∘ F) = proximity (L ∘ fill f)

end Bridge
end FourVolumeAnalysis.Nevanlinna.Expected
