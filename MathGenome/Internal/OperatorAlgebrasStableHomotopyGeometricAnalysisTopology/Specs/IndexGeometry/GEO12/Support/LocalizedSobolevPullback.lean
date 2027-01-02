import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.WeakDerivativeSpaces

open MeasureTheory TopologicalSpace Filter ExpandedFA.Distributions ExpandedFA.Sobolev
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open scoped ENNReal Topology

namespace Specs.IndexGeometry.GEO12.Support.LocalizedSobolevPullback

def localizedPullback : Prop :=
  ∀ {K : Type} [RCLike K] {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ →
  ∀ (D U : Opens (Domain n)), U ≤ D →
  ∀ (a : Domain n → K) (Φ : Domain n → Domain n),
  ContDiffOn ℝ (⊤ : ℕ∞) a D → ContDiffOn ℝ (⊤ : ℕ∞) Φ U →
  (∀ x ∈ D, x ∉ U → ∀ᶠ y in 𝓝[D] x, a y = 0) →
  ∀ A B C : ℝ, (∀ x ∈ U, ‖a x‖ ≤ A) →
  (∀ x ∈ U, ‖fderiv ℝ a x‖ ≤ B) → (∀ x ∈ U, ‖fderiv ℝ Φ x‖ ≤ C) →
  ∀ J : ℝ≥0∞, J ≠ ∞ → AEMeasurable Φ (volume.restrict (U : Set (Domain n))) →
  Measure.map Φ (volume.restrict (U : Set (Domain n))) ≤ J • volume →
  ∃ T : SobolevSpace K n ⊤ 1 p →L[K] SobolevSpace K n D 1 p,
    ∀ (u : SobolevSpace K n ⊤ 1 p) (f : Domain n → K), ContDiff ℝ (⊤ : ℕ∞) f →
    u.val (zeroIndex n 1) =ᵐ[volume] f →
    (T u).val (zeroIndex n 1) =ᵐ[volume.restrict (D : Set (Domain n))]
      fun x => a x * f (Φ x)

end Specs.IndexGeometry.GEO12.Support.LocalizedSobolevPullback
