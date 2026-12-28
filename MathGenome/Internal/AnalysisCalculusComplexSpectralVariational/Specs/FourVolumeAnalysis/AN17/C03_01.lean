import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex
import Mathlib.Analysis.Normed.Module.Basic

namespace FourVolumeAnalysis.AN17.Specs

universe u

/-- Theorem 2.1, evaluated on the canonical image of X, including infinite values. -/
def fenchel_moreau : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : X → WithTop ℝ), Proper f → IsConvex f → IsLowerSemicontinuous f →
    ∀ x : X, toEReal (f x) = biconjugate f x

/-- Theorem 2.1, equality at a finite primal and dual pair. -/
def fenchel_equality_iff_subgradient : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : X → WithTop ℝ), Proper f → IsConvex f →
    ∀ (x : X) (ξ : X →L[ℝ] ℝ), x ∈ effectiveDomain f →
    (∃ s : ℝ, conjugate f ξ = (s : EReal)) →
    (toEReal (f x) + conjugate f ξ = (ξ x : EReal) ↔ ξ ∈ subdifferential f x)

end FourVolumeAnalysis.AN17.Specs
