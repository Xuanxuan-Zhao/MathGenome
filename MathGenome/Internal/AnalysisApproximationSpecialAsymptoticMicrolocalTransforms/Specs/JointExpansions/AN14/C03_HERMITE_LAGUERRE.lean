import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HermiteRodrigues
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaguerreRodrigues
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.MomentDensity

open MeasureTheory Polynomial Real Set
noncomputable section
namespace JointExpansions.AN14

def hermiteWeight (x : ℝ) := exp (-(x^2))
def laguerreWeight (a : ℝ) := (Ioi (0 : ℝ)).indicator (fun x => x ^ a * exp (-x))

def completeWeightedSystem (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ → ℝ) : Prop :=
  let μ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (w x))
  Integrable (fun x : ℝ => exp (2*(1/4)*|x|)) μ ∧
  ∃ f : ℕ → Lp ℂ 2 μ,
    (∀ n, ⇑(f n) =ᵐ[μ] fun x => Complex.ofReal ((P n).eval x)) ∧
    (∀ m n, m ≠ n → inner ℂ (f m) (f n) = 0) ∧
    (∀ n, ‖f n‖^2 = N n) ∧
    Dense (↑(Submodule.span ℂ (Set.range f)) : Set (Lp ℂ 2 μ))

namespace Specs

def hermite_system : Prop :=
  hermitePhys_rodrigues ∧ completeWeightedSystem hermiteWeight hermitePhys
    (fun n => 2^n * n.factorial * √π)

def laguerre_system : Prop :=
  laguerre_rodrigues ∧ ∀ a : ℝ, -1 < a →
    completeWeightedSystem (laguerreWeight a) (laguerre a)
      (fun n => Gamma (n+a+1) / n.factorial)

end Specs
end JointExpansions.AN14
