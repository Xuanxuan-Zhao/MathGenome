import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

open Metric Set
namespace FourVolumes.AN05.Expected

/-- On the open product sets we use complex Fréchet differentiability.
In linear coordinates this is equivalent to the local power series definition. -/
def hartogsFigure : Prop :=
  ∀ {m : ℕ} {U V : Set (Cn m)} {r R : ℝ} {f : Cn m × ℂ → ℂ},
    IsDomain U → V ⊆ U → V.Nonempty → IsOpen V → 0 < r → r < R →
    let S := (U ×ˢ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}) ∪ (V ×ˢ ball (0 : ℂ) R)
    DifferentiableOn ℂ f S →
    ∃ g : Cn m × ℂ → ℂ, DifferentiableOn ℂ g (U ×ˢ ball (0 : ℂ) R) ∧
      EqOn g f S ∧ ∀ h : Cn m × ℂ → ℂ, DifferentiableOn ℂ h (U ×ˢ ball (0 : ℂ) R) →
        EqOn h f S → EqOn h g (U ×ˢ ball (0 : ℂ) R)

end FourVolumes.AN05.Expected
