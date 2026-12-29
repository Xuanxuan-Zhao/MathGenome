import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace A056.Varifold.DensityTransferSpec

def transfer : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (v : ℕ → Varifold U m) (V : Varifold U m),
    1 ≤ m → WeaklyConverges atTop v V →
    ∀ ν : ℕ → Measure U, (∀ i, (v i).HasFirstVariationNorm (ν i)) →
    (∀ K : Set U, IsCompact K → (⨆ i, (v i).weight K) < ∞) →
    (∀ K : Set U, IsCompact K → (⨆ i, ν i K) < ∞) →
    ∀ b : ℝ, 0 < b → ∀ D : ℕ → Set U,
    (∀ K : Set U, IsCompact K →
      Tendsto (fun i => (v i).weight (D i ∩ K)) atTop (𝓝 0)) →
    (∀ i (x : U), x ∉ D i → ENNReal.ofReal b ≤ (v i).lowerTheta x.val) →
    ∀ᵐ x ∂V.weight, ENNReal.ofReal b ≤ V.lowerTheta x.val

def finiteDensity : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m →
    V.LocallyBoundedFirstVariation →
    ∀ᵐ x ∂V.weight, ∃ c : ℝ≥0∞, c < ∞ ∧ V.HasTheta x.val c

end A056.Varifold.DensityTransferSpec
