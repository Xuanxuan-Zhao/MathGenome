import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C06_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.PairingEndpoint
import MathGenome.Internal.RealAnalysis.D11.Ch20.LpDualArbitraryMeasure
import MathGenome.Internal.RealAnalysis.D11.Ch20.EndpointSurjectivityFailure

open MeasureTheory D11.Ch20.IntegralPairing D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u
namespace JointAnalysis.AN03.C06_02

variable {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]

theorem integral_formula (μ : Measure X) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (g : Lp 𝕜 q μ) (f : Lp 𝕜 p μ) :
    Integrable (fun x => f x * g x) μ ∧
      pairing μ p q g f = ∫ x, f x * g x ∂μ :=
  pairing_eq_integral μ p q g f

theorem duality (μ : Measure X) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (hp : 1 < p) (ht : p < ∞) :
    Isometry (pairing (𝕜 := 𝕜) μ p q) ∧ Function.Bijective (pairing (𝕜 := 𝕜) μ p q) :=
  D11.Ch20.LpDualArbitraryMeasure.lp_dual_arbitrary_measure (𝕜 := 𝕜) μ p q hp ht.ne

theorem endpoint_sigmaFinite (μ : Measure X) [SigmaFinite μ] :
    Isometry (pairing (𝕜 := 𝕜) μ 1 ∞) ∧ Function.Bijective (pairing (𝕜 := 𝕜) μ 1 ∞) :=
  PairingEndpoint.pairing_sigmaFinite μ

theorem endpoint_semifinite (μ : Measure X) (h : semifinite μ) :
    Isometry (pairing (𝕜 := 𝕜) μ 1 ∞) :=
  PairingEndpoint.pairing_isometry μ h

open Specs.D11.Ch20.EndpointSurjectivityFailure (μ)

theorem endpoint_failure : semifinite μ ∧ ¬ SigmaFinite μ ∧
    ¬ Function.Surjective (pairing (𝕜 := 𝕜) μ 1 ∞) := by
  refine ⟨?_, D11.Ch20.EndpointSurjectivityFailure.not_sigmaFinite, ?_⟩
  · intro E hE
    refine (D11.Ch20.EndpointSurjectivityFailure.semifinite E hE).trans ?_
    exact iSup_congr fun A => iSup_comm
  · let : MeasurableSpace 𝕜 := borel 𝕜
    let : BorelSpace 𝕜 := ⟨rfl⟩
    obtain ⟨ℓ, _, _, _, hℓ⟩ :=
      D11.Ch20.EndpointSurjectivityFailure.endpoint_surjectivity_failure (𝕜 := 𝕜)
    intro hsurj
    obtain ⟨g, rfl⟩ := hsurj ℓ
    exact hℓ ⟨⇑g, (Lp.stronglyMeasurable g).measurable, Lp.memLp g,
      fun f => PairingEndpoint.pairing_apply μ g f⟩

end JointAnalysis.AN03.C06_02
