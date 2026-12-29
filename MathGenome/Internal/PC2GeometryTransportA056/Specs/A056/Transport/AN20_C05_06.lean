import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation

open MeasureTheory
namespace A056.OT.Spec

def displacementLower : Prop :=
  ∀ {d : ℕ} (μ₀ μ₁ ν : Pp (E d) 2 (by norm_num))
    (γ : unitInterval → Pp (E d) 2 (by norm_num)),
    IsDisplacementInterpolation μ₀ μ₁ γ → ∀ t : unitInterval,
    (1 - (t : ℝ)) * Wp μ₀ ν ^ 2 + (t : ℝ) * Wp μ₁ ν ^ 2 -
      (t : ℝ) * (1 - (t : ℝ)) * Wp μ₀ μ₁ ^ 2 ≤ Wp (γ t) ν ^ 2

/-- Optimality of the two indicated projections includes the three marginal conditions. -/
def generalizedUpper : Prop :=
  ∀ {d : ℕ} (μ₀ μ₁ ν : Pp (E d) 2 (by norm_num))
    (L : ProbabilityMeasure ((E d × E d) × E d)),
    IsPowerOptimal μ₀ ν (L.map (fun a => (a.1.1, a.2))) →
    IsPowerOptimal μ₁ ν (L.map (fun a => (a.1.2, a.2))) →
    ∀ t : unitInterval, ∃ ρ : Pp (E d) 2 (by norm_num),
      ρ.law = L.map (fun a => interpolatePoint t a.1) ∧
      Wp ρ ν ^ 2 ≤ (1 - (t : ℝ)) * Wp μ₀ ν ^ 2 + (t : ℝ) * Wp μ₁ ν ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * (∫ a, ‖a.1.1 - a.1.2‖ ^ 2 ∂L.toMeasure)

end A056.OT.Spec
