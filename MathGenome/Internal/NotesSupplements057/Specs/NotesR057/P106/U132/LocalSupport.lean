import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.ConvexAnalysis.Subgradients
import Mathlib.Analysis.Calculus.FDeriv.Basic

open Topology VariationalNotes.ConvexAnalysis.Specs
universe u

/-- R057-P1-06-132. A real representative is needed only near zero. -/
def NotesR057.P106.U132.Specs.localSupport : Prop :=
  ∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : Y → WithTop ℝ) (f : Y → ℝ) (D : Y →L[ℝ] ℝ),
    IsConvex v → (∀ᶠ z in 𝓝 (0 : Y), v z = (f z : WithTop ℝ)) →
    HasFDerivAt f D 0 →
    (∀ z, ((f 0 + D z : ℝ) : WithTop ℝ) ≤ v z) ∧ subdifferential v 0 = {D}
