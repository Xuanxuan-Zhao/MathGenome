import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_07
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGibbsEntropy

open MeasureTheory
open scoped ENNReal
namespace A056.OT.Spec

def smoothHWI : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ} (hv : ContDiff ℝ 1 V),
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∃ (h₀ : 0 < gibbsMass V) (hf : gibbsMass V < ∞)
      (hm : HasFiniteMoment 2 (gibbsLaw V h₀ hf)),
    let γ : Pp (E d) 2 (by norm_num) := ⟨gibbsLaw V h₀ hf, hm⟩
    ∀ (μ : Pp (E d) 2 (by norm_num)) (ρ : E d → ℝ) (hr : PositiveC1Density μ.law ρ)
      (C : ℝ), (∀ x, ‖gradient (Real.log ∘ ρ) x‖ ≤ C * (1 + ‖x‖)) →
      relativeEntropy μ.law γ.law < ⊤ → MemLp (gradient V) 2 (μ.law : Measure (E d)) →
      ∃ hi : relativeFisher V μ.law ρ hv hr < ∞,
        let I := relativeFisherReal V μ.law ρ hv hr hi
        let D := Wp μ γ
        relativeEntropy μ.law γ.law ≤ (↑(D * Real.sqrt I - K / 2 * D ^ 2 : ℝ) : EReal) ∧
        D * Real.sqrt I - K / 2 * D ^ 2 ≤ 1 / (2 * K) * I

end A056.OT.Spec
