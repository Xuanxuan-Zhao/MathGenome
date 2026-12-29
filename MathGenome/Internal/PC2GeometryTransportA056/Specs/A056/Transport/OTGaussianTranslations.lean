import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGibbsEntropy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPowerOptimum

open MeasureTheory
open scoped ENNReal
namespace A056.OT.Spec

def gaussianTranslations : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ a : E d,
    let V := fun x : E d => K / 2 * ‖x‖ ^ 2
    ∃ (h₀ : 0 < gibbsMass V) (hf : gibbsMass V < ∞),
      let γ := gibbsLaw V h₀ hf
      let μ := γ.map (fun x => x + a)
      ∃ (hμ : HasFiniteMoment 2 μ) (hγ : HasFiniteMoment 2 γ),
        Wp (hp := by norm_num) (⟨μ,hμ⟩ : Pp (E d) 2 (by norm_num)) ⟨γ,hγ⟩ ^ 2 = ‖a‖ ^ 2 ∧
        relativeEntropy μ γ = ((K * ‖a‖ ^ 2 / 2 : ℝ) : EReal)

end A056.OT.Spec
