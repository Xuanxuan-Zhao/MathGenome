import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWeightedDensity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory
namespace A056.OT.Spec

def weightedHWIFor {d : ℕ} (K : ℝ) (V : E d → ℝ) : Prop :=
  ∃ (h₀ : 0 < gibbsMass V) (hf : gibbsMass V < ⊤)
    (hm : HasFiniteMoment 2 (gibbsLaw V h₀ hf)),
  let γ : Pp (E d) 2 (by norm_num) := ⟨gibbsLaw V h₀ hf, hm⟩
  let m := γ.law.toMeasure
  ∀ (g : E d → ℝ) (G : E d → E d), WeakGradientL2Loc g G →
    (∫ x, g x ^ 2 ∂m) = 1 → MemLp G 2 m →
    ∃ μ : Pp (E d) 2 (by norm_num),
      μ.law.toMeasure = m.withDensity (fun x => ENNReal.ofReal (g x ^ 2)) ∧
      let D := Wp μ γ
      let A := ∫ x, ‖G x‖ ^ 2 ∂m
      relativeEntropy μ.law γ.law ≤ (↑(2 * D * Real.sqrt A - K / 2 * D ^ 2 : ℝ) : EReal) ∧
      2 * D * Real.sqrt A - K / 2 * D ^ 2 ≤ 2 / K * A

def weightedHWI : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, ContDiff ℝ 1 V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    (∃ C : ℝ, ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖)) → weightedHWIFor K V

def gaussianWeightedHWI : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K →
    weightedHWIFor K (fun x : E d => K / 2 * ‖x‖ ^ 2)

end A056.OT.Spec
