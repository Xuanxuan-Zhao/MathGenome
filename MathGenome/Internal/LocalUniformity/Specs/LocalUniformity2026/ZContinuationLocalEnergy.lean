import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuationInitialEnergy
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuationGreen

namespace LocalUniformity.Eisenstein.ZContinuationLocalEnergySpec

open MeasureTheory Topology Filter
open scoped ContDiff
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec
open KubSpec (Group level)
open ZContinuationCutoffSpec (IsHeightCutoff cutoffMean eigenvalue)
open ZContinuationInitialEnergySpec (Represents convergenceDomain CommonInvariance
  combination meanLeading)
open ZContinuationGreenSpec (quotientGradient)

noncomputable section

attribute [local instance] ZEnergySpec.orbitBorel

/-- Multiplication on the graph completion with its weak gradient product rule. -/
def multiplicationStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer}, Geometry H m →
    ∀ (d : VolumeFrame H) (χ : OrbitSpace H → ℂ), SmoothTest χ →
    ∃ A : EnergySpace d →L[ℂ] EnergySpace d,
      ∀ u, Represents (A u) (fun x => χ x * scalarMap d u x) ∧
        (fun x => gradientMap d (A u) x) =ᵐ[d.measure]
          (fun x => χ x • gradientMap d u x + scalarMap d u x • quotientGradient d χ x)

/-- The prescribed cutoff mean, multiplied by a compact smooth function,
is a meromorphic family in the same energy graph. -/
def localizedMeanStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ}, Geometry H m → 2 ≤ T →
    ∀ (d : VolumeFrame H) (e : Ends H m T)
      (χ₀ : ℝ → ℝ) (c : Fin e.count → ℂ) (b : Fin e.count → ℂ → ℂ),
      IsHeightCutoff T χ₀ →
      (∀ i, AnalyticOnNhd ℂ (b i) CuspSpec.continuationDomain) →
      ∀ (χ : OrbitSpace H → ℂ), SmoothTest χ →
      ∃ Vχ : ℂ → EnergySpace d, MeromorphicOn Vχ CuspSpec.continuationDomain ∧
        ∀ s, Represents (Vχ s) (fun x => χ x * cutoffMean e χ₀ c b s x)

/-- Local continuation and the full weak eigenfunction identity. Agreement
in the starting half-plane is expressed on punctured neighborhoods so the
exceptional points of the meromorphic construction are allowed. -/
def localContinuationStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (H : Subgroup Group),
    let m := level * π.val
    Geometry H m → CommonInvariance ν π H →
    ∀ T ≥ (2 : ℝ), ∀ (d : VolumeFrame H) (e : Ends H m T)
      (χ₀ : ℝ → ℝ) (b : Fin e.count → ℂ → ℂ), IsHeightCutoff T χ₀ →
      (∀ i, AnalyticOnNhd ℂ (b i) CuspSpec.continuationDomain) →
      let V₀ := cutoffMean e χ₀ (fun i => meanLeading ν π a (e.endAt i).representative) b
      ∀ U₀ : ℂ → EnergySpace d, MeromorphicOn U₀ CuspSpec.continuationDomain →
        (∀ s ∈ convergenceDomain, ∀ᶠ z in 𝓝[≠] s,
          ∃ f : OrbitSpace H → ℂ,
            (∀ p : Upper, f (project H p) = combination ν π a p.val z) ∧
            Represents (U₀ z) (f - V₀ z)) →
        ∀ χ : OrbitSpace H → ℂ, SmoothTest χ →
          ∃ Fχ : ℂ → EnergySpace d, MeromorphicOn Fχ CuspSpec.continuationDomain ∧
            (∀ s ∈ CuspSpec.continuationDomain, ∀ᶠ z in 𝓝[≠] s,
              Represents (Fχ z) (fun x => χ x * (scalarMap d (U₀ z) x + V₀ z x))) ∧
            ∀ (φ : OrbitSpace H → ℂ), SmoothTest φ →
              (∃ O : Set (OrbitSpace H), IsOpen O ∧ tsupport φ ⊆ O ∧
                Set.EqOn χ (fun _ => 1) O) →
              ∀ v : EnergySpace d, Represents v φ →
              ∀ s ∈ CuspSpec.continuationDomain, ∀ᶠ z in 𝓝[≠] s,
                energyPair (Fχ z) v -
                  (1 + eigenvalue z) * l2Pair (scalarMap d (Fχ z)) (scalarMap d v) = 0

end
end LocalUniformity.Eisenstein.ZContinuationLocalEnergySpec
