import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGroups
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.AffineMixGateSpec

open AffineCentreSpec AffineGroupsSpec CodingModelSpec

/-- For every fixed bounded observable, the joint expectation with the gate
converges to its expectation times the fixed gate constant. Measurability and
the bound may hold modulo null sets under the unit prefix law. -/
def mixGateStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (model : PrefixModel Ω)
    (lambda₀ : ℝ) (_ : 0 < lambda₀) (r : ℕ) (_ : 0 < r)
    (readings : Fin r → Reading)
    (partitions : ∀ Y : ℝ, PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀)),
    (∀ i, Tendsto (fun Y => reciprocalSum ((partitions Y).groups i)) atTop
      (𝓝 (beta lambda₀ r))) →
    let μ := model.M ⟨1, by norm_num⟩
    ∀ (F : Ω → ℝ), AEMeasurable F μ → (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
      Tendsto (fun Y => ∫ x, F x * gate (partitions Y) readings (model.z x) ∂μ)
        atTop (𝓝 (gateConstant lambda₀ r * ∫ x, F x ∂μ))

/-- The gate identity for complex observables. -/
def mixGateComplexStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (model : PrefixModel Ω)
    (lambda₀ : ℝ) (_ : 0 < lambda₀) (r : ℕ) (_ : 0 < r)
    (readings : Fin r → Reading)
    (partitions : ∀ Y : ℝ, PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀)),
    (∀ i, Tendsto (fun Y => reciprocalSum ((partitions Y).groups i)) atTop
      (𝓝 (beta lambda₀ r))) →
    let μ := model.M ⟨1, by norm_num⟩
    ∀ (F : Ω → ℂ), AEMeasurable F μ → (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
      Tendsto (fun Y => ∫ x, F x * (gate (partitions Y) readings (model.z x) : ℂ) ∂μ)
        atTop (𝓝 ((gateConstant lambda₀ r : ℂ) * ∫ x, F x ∂μ))

end OrdinaryV89.AffineMixGateSpec
