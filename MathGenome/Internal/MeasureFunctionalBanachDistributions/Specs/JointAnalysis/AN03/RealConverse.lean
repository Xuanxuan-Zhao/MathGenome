import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.SemifiniteOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.UnionFunctional

open MeasureTheory D11.Ch20.PairingNormEndpoint D11.Ch20.IntegralPairing
open scoped ENNReal
universe u v
namespace Specs.JointAnalysis.AN03.RealConverse
open Specs.JointAnalysis.AN03.D02_01

def union_density : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X}, semifinite μ →
    Function.Surjective (pairing (𝕜 := ℝ) μ 1 ∞) →
    ∀ {ι : Type v} (A : ι → Set X), (∀ i, MeasurableSet (A i)) →
    ∃ (L : Lp ℝ 1 μ →L[ℝ] ℝ) (g : X → ℝ),
      (∀ f : Lp ℝ 1 μ, (∀ᵐ x ∂μ, 0 ≤ f x) →
        L f = ⨆ t : Finset ι, ∫ x in ⋃ i ∈ t, A i, f x ∂μ) ∧
      Measurable g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧
      (∀ f, L f = ∫ x, f x * g x ∂μ) ∧
      (∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ i, ∀ᵐ x ∂μ, (A i).indicator (fun _ => (1 : ℝ)) x ≤ g x) ∧
      (∀ H : Set X, MeasurableSet H → (∀ i, essentialLEValue μ (A i) H) →
        ∀ᵐ x ∂μ, g x ≤ H.indicator (fun _ => (1 : ℝ)) x) ∧
      essentialSupValue μ (Set.range A) {x | 1 / 2 < g x}

def localizable_of_surjective : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X}, semifinite μ →
    Function.Surjective (pairing (𝕜 := ℝ) μ 1 ∞) → localizableValue μ

end Specs.JointAnalysis.AN03.RealConverse
