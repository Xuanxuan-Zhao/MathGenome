import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OrdinaryLaplace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LaplaceInterior

open MeasureTheory Set
namespace JointExpansions.AN16.Expected

def ordinaryFromPoint : Prop :=
  ∀ (f : ℝ → ℂ) (s₀ : ℂ), OrdinaryConvergent f s₀ →
    (∀ s : ℂ, s₀.re < s.re →
      Integrable (fun t : ℝ => Complex.exp (-(s-s₀)*t) * laplacePartial f s₀ t) halfLine ∧
      HasOrdinaryLaplace f s ((s-s₀) * laplace (laplacePartial f s₀) (s-s₀)) ∧
      ordinaryLaplace f s = (s-s₀) * laplace (laplacePartial f s₀) (s-s₀)) ∧
    DifferentiableOn ℂ (fun s => (s-s₀) * laplace (laplacePartial f s₀) (s-s₀))
      {s | s₀.re < s.re}

def absoluteToOrdinary : Prop :=
  ∀ (f : ℝ → ℂ) (s : ℂ), Integrable (laplaceWeight s.re f) halfLine →
    HasOrdinaryLaplace f s (laplace f s) ∧ ordinaryLaplace f s = laplace f s

def ordinaryInterior : Prop :=
  ∀ f : ℝ → ℂ, ordinaryAbscissa f ≤ laplaceAbscissa f ∧
    (∀ s : ℂ, ordinaryAbscissa f < s.re → OrdinaryConvergent f s) ∧
    (∀ s : ℂ, (s.re : EReal) < ordinaryAbscissa f → ¬ OrdinaryConvergent f s) ∧
    DifferentiableOn ℂ (ordinaryLaplace f) {s | ordinaryAbscissa f < s.re}

end JointExpansions.AN16.Expected
