import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.PairingEndpoint
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch20.EndpointSurjectivityFailure

open MeasureTheory D11.Ch20.IntegralPairing D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u
namespace Specs.JointAnalysis.AN03.C06_02

def integral_formula : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    (μ : Measure X) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (g : Lp 𝕜 q μ) (f : Lp 𝕜 p μ),
    Integrable (fun x => f x * g x) μ ∧
      pairing μ p q g f = ∫ x, f x * g x ∂μ

def duality : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    (μ : Measure X) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q], 1 < p → p < ∞ →
    Isometry (pairing (𝕜 := 𝕜) μ p q) ∧ Function.Bijective (pairing (𝕜 := 𝕜) μ p q)

def endpoint_sigmaFinite : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ],
    Isometry (pairing (𝕜 := 𝕜) μ 1 ∞) ∧ Function.Bijective (pairing (𝕜 := 𝕜) μ 1 ∞)

def endpoint_semifinite : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    (μ : Measure X), semifinite μ → Isometry (pairing (𝕜 := 𝕜) μ 1 ∞)

open Specs.D11.Ch20.EndpointSurjectivityFailure (μ)

def endpoint_failure : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜], semifinite μ ∧ ¬ SigmaFinite μ ∧
    ¬ Function.Surjective (pairing (𝕜 := 𝕜) μ 1 ∞)

end Specs.JointAnalysis.AN03.C06_02
