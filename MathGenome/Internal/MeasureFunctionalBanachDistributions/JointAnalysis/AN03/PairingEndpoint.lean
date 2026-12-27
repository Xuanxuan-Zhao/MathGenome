import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.PairingEndpoint
import MathGenome.Internal.RealAnalysis.D11.Ch20.LoneDualSigmafinite

open MeasureTheory D11.Ch20.IntegralPairing D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u
namespace JointAnalysis.AN03.PairingEndpoint

variable {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]

theorem pairing_apply (μ : Measure X) (g : Lp 𝕜 ∞ μ) (f : Lp 𝕜 1 μ) :
    Integrable (fun x => f x * g x) μ ∧
      pairing μ 1 ∞ g f = ∫ x, f x * g x ∂μ :=
  pairing_eq_integral μ 1 ∞ g f

theorem pairing_isometry (μ : Measure X) (hμ : semifinite μ) :
    Isometry (pairing (𝕜 := 𝕜) μ 1 ∞) :=
  AddMonoidHomClass.isometry_of_norm _ (pairing_norm_endpoint μ hμ)

theorem pairing_sigmaFinite (μ : Measure X) [SigmaFinite μ] :
    Isometry (pairing (𝕜 := 𝕜) μ 1 ∞) ∧ Function.Bijective (pairing (𝕜 := 𝕜) μ 1 ∞) := by
  obtain ⟨T, hT⟩ := D11.Ch20.LoneDualSigmafinite.lone_dual_sigmafinite (𝕜 := 𝕜) μ
  have heq : ⇑(pairing (𝕜 := 𝕜) μ 1 ∞) = ⇑T := by
    funext g
    apply ContinuousLinearMap.ext
    intro f
    exact (pairing_apply μ g f).2.trans (hT g f).2.symm
  rw [heq]
  exact ⟨T.isometry, T.bijective⟩

end JointAnalysis.AN03.PairingEndpoint
