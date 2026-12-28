import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexAnalysis.Conjugates

namespace FourVolumeAnalysis.AN17

universe u

/-- AN-17's conjugate uses the finite effective domain in VariationalNotes. -/
noncomputable abbrev conjugate {X : Type u} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (f : X → WithTop ℝ) (ξ : X →L[ℝ] ℝ) : EReal :=
  VariationalNotes.ConvexAnalysis.Specs.conjugate f ξ

/-- Every omitted point contributes minus infinity to the unrestricted supremum. -/
theorem conjugate_eq_iSup_sub {X : Type u} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (f : X → WithTop ℝ) (ξ : X →L[ℝ] ℝ) :
    conjugate f ξ = ⨆ x : X, (ξ x : EReal) - toEReal (f x) :=
  VariationalNotes.ConvexAnalysis.conjugate_eq_iSup_sub f ξ

end FourVolumeAnalysis.AN17
