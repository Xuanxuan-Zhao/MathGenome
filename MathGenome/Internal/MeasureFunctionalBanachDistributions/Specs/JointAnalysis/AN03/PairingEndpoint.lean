import MathGenome.Internal.RealAnalysis.D11.Ch20.PairingNormEndpoint

open MeasureTheory D11.Ch20.IntegralPairing D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u
namespace Specs.JointAnalysis.AN03.PairingEndpoint

def pairing_apply : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    (μ : Measure X) (g : Lp 𝕜 ∞ μ) (f : Lp 𝕜 1 μ),
    Integrable (fun x => f x * g x) μ ∧
      pairing μ 1 ∞ g f = ∫ x, f x * g x ∂μ

def pairing_isometry : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    (μ : Measure X), semifinite μ → Isometry (pairing (𝕜 := 𝕜) μ 1 ∞)

def pairing_sigmaFinite : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ],
    Isometry (pairing (𝕜 := 𝕜) μ 1 ∞) ∧ Function.Bijective (pairing (𝕜 := 𝕜) μ 1 ∞)

end Specs.JointAnalysis.AN03.PairingEndpoint
