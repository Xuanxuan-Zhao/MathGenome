import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C03_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Convex
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexAnalysis.Subgradients
import Mathlib.Analysis.LocallyConvex.WithSeminorms

namespace FourVolumeAnalysis.AN17

universe u

theorem fenchel_moreau {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (f : X → WithTop ℝ) (hp : Proper f) (hc : IsConvex f)
    (hl : IsLowerSemicontinuous f) (x : X) :
    toEReal (f x) = biconjugate f x :=
  VariationalNotes.ConvexAnalysis.fenchel_moreau f hp hc hl x

theorem fenchel_equality_iff_subgradient {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (f : X → WithTop ℝ)
    (_hp : Proper f) (_hc : IsConvex f) (x : X) (ξ : X →L[ℝ] ℝ)
    (hx : x ∈ effectiveDomain f) (_hξ : ∃ s : ℝ, conjugate f ξ = (s : EReal)) :
    toEReal (f x) + conjugate f ξ = (ξ x : EReal) ↔ ξ ∈ subdifferential f x :=
  (VariationalNotes.ConvexAnalysis.subgradient_iff_fenchel_equality f x hx ξ).symm

end FourVolumeAnalysis.AN17
