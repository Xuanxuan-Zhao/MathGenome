import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTConfiningConvexity

open MeasureTheory
open scoped ENNReal
namespace A056.OT.Spec

def confiningTransportEntropy : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, Continuous V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∃ (h₀ : 0 < gibbsMass V) (hf : gibbsMass V < ∞)
      (hm : HasFiniteMoment 2 (gibbsLaw V h₀ hf)),
      let γ : Pp (E d) 2 (by norm_num) := ⟨gibbsLaw V h₀ hf, hm⟩
      (∀ (μ ν : Pp (E d) 2 (by norm_num)) (c : unitInterval → Pp (E d) 2 (by norm_num)),
        relativeEntropy μ.law γ.law < ⊤ → relativeEntropy ν.law γ.law < ⊤ →
        IsWpGeodesicFrom μ ν c →
        KConvexAlong K (fun ξ => relativeEntropy ξ.law γ.law) μ ν c) ∧
      ∀ μ : Pp (E d) 2 (by norm_num),
        ((Wp μ γ ^ 2 : ℝ) : EReal) ≤ ((2 / K : ℝ) : EReal) * relativeEntropy μ.law γ.law

def gaussianTransportEquality : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ a : E d,
    let V := fun x : E d => K / 2 * ‖x‖ ^ 2
    ∃ (h₀ : 0 < gibbsMass V) (hf : gibbsMass V < ∞),
      let γ := gibbsLaw V h₀ hf
      let μ := γ.map (fun x => x + a)
      ∃ (hμ : HasFiniteMoment 2 μ) (hγ : HasFiniteMoment 2 γ),
        ((Wp (hp := by norm_num) (⟨μ,hμ⟩ : Pp (E d) 2 (by norm_num)) ⟨γ,hγ⟩ ^ 2 : ℝ) : EReal) =
          ((2 / K : ℝ) : EReal) * relativeEntropy μ γ

end A056.OT.Spec
