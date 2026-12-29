import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.SecondTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.ODEData

namespace JointExpansions.AN15.Averaging.Second
open ODE

/-- The normalized primitive is constructed by integration and centering.
The comparison applies to every pair of solutions with matching initial data. -/
def secondAverageType : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P B : ℝ} {f g : ℝ → E → E} {df dg : ℝ → E → E →L[ℝ] E},
    0 < P → Twice P B f df → Twice P B g dg → (∀ x, mean P f x = 0) →
    Corrector P (centered P f) f ∧
    let A := mean P (drift P f g df)
    ∀ T : ℝ, 0 < T →
      (∀ x₀, ∃ X, SolvesIVP 0 T 0 (fun _ => A) x₀ X) ∧
      ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < η →
        let F := fun t x => ε • f t x + ε^2 • g t x
        ∀ x₀, (∃ x, SolvesIVP 0 (T/ε^2) 0 F x₀ x) ∧
          ∀ x X, SolvesIVP 0 (T/ε^2) 0 F x₀ x → SolvesIVP 0 T 0 (fun _ => A) x₀ X →
            uniformErrorLE 0 (T/ε^2) x (fun t => X (ε^2 * t)) (C * ε)

end JointExpansions.AN15.Averaging.Second
