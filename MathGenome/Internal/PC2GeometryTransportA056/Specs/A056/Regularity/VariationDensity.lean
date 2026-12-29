import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData

open MeasureTheory Metric Set
open scoped ENNReal
namespace A056.Varifold.VariationDensitySpec

def measurable_variation_good : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (σ : Measure U),
    V.HasFirstVariationNorm σ → ∀ A R : ℝ,
    MeasurableSet {x : U | ∀ r ∈ Ioo 0 R,
      σ (ball x r) ≤ ENNReal.ofReal A * V.weight (ball x r)}

def ae_variation_bound : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m →
    ∀ σ : Measure U, V.HasFirstVariationNorm σ →
    ∀ᵐ x ∂V.weight, ∃ A R : ℝ, 0 < A ∧ V.admissibleRadius x.val R ∧
      ∀ r ∈ Ioo 0 R, 0 < V.weight (ball x r) ∧
        σ (ball x r) ≤ ENNReal.ofReal A * V.weight (ball x r)

def ae_finite_density : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m →
    V.LocallyBoundedFirstVariation →
    ∀ᵐ x ∂V.weight, ∃ c : ℝ≥0∞, c < ∞ ∧ V.HasTheta x.val c

end A056.Varifold.VariationDensitySpec
