import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeylOscillation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_02

open Filter Topology
open scoped ContDiff
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.WeylIdentity.Expected
open WeylOscillation

/-- Only pointwise convergence at order zero is needed under uniform bounds. -/
def strong : Prop := ∀ {d : ℕ} (h : SemiParam) (s : ℕ → Phase d → ℂ)
    (a : Family d), IsSemiSymbol a →
    (∀ n, ContDiff ℝ ∞ (s n)) →
    (∀ k : ℕ, ∃ C : ℝ, ∀ n z, ‖iteratedFDeriv ℝ k (s n) z‖ ≤ C) →
    (∀ z, Tendsto (fun n => s n z) atTop (𝓝 (a h z))) →
    ∀ u : L2 d, Tendsto (fun n => boundedWeyl h (s n) u) atTop (𝓝 (boundedWeyl h (a h) u))

def composition : Prop := ∀ {d : ℕ} (a b : Family d), IsSemiSymbol a → IsSemiSymbol b →
  ∀ h, boundedWeyl h (product a b h) = (boundedWeyl h (a h)).comp (boundedWeyl h (b h))

end JointExpansions.AN19.WeylIdentity.Expected
