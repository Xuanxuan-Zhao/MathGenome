import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GermChains
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.UniformExistence

open Metric Set Filter Topology
open D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits
open JointExpansions.AN14

namespace Specs.JointExpansions.AN14

/-- A single solution on a disk about the endpoint represents the entire tail.
Observations need only agree at arbitrarily late occurrences, and are compared
on punctured neighborhoods so their assigned values at poles are immaterial. -/
def compactDataType : Prop :=
  uniformExistenceType ∧
  ∀ {n m : ℕ} {U : Set (FieldPoint n m)} {f : FieldPoint n m → State n}
    {p : State m} {s : Set ℝ} {γ : ℝ → ℂ} {Z : ℝ → ℂ → State n}
    {b : ℝ} {a : ℂ} {w : State n} {τ : ℕ → ℝ},
    IsOpen U → CoordinateHolomorphicOn U f → s.OrdConnected →
    HolChain s γ Z →
    (∀ t ∈ s, ∀ᶠ z in 𝓝 (γ t), fieldPoint z (Z t z) p ∈ U ∧
      HasDerivAt (Z t) (f (fieldPoint z (Z t z) p)) z) →
    Tendsto γ (𝓝[s ∩ Iio b] b) (𝓝 a) →
    Tendsto τ atTop (𝓝[s ∩ Iio b] b) →
    Tendsto (fun k => Z (τ k) (γ (τ k))) atTop (𝓝 w) →
    fieldPoint a w p ∈ U →
    ExtendsAcross (AnalyticAt ℂ) s γ Z b a ∧
    ∃ r : ℝ, 0 < r ∧ ∃ u : ℂ → State n, u a = w ∧
      (∀ z ∈ ball a r, AnalyticAt ℂ u z ∧ fieldPoint z (u z) p ∈ U ∧
        HasDerivAt u (f (fieldPoint z (u z) p)) z) ∧
      (∀ᶠ t in 𝓝[s ∩ Iio b] b, γ t ∈ ball a r ∧ u =ᶠ[𝓝 (γ t)] Z t) ∧
      ∀ (O : ℂ → State n → ℂ) (Y : ℝ → ℂ → ℂ), MerChain s γ Y →
        (∃ᶠ t in 𝓝[s ∩ Iio b] b, Y t =ᶠ[𝓝[≠] (γ t)] fun z => O z (Z t z)) →
        MeromorphicAt (fun z => O z (u z)) a →
        ExtendsAcross MeromorphicAt s γ Y b a ∧
          ∀ᶠ t in 𝓝[s ∩ Iio b] b, Y t =ᶠ[𝓝[≠] (γ t)] fun z => O z (u z)

end Specs.JointExpansions.AN14
