import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeGrids

namespace LocalUniformity.InvPolarizeSpec

open InvMultidegreeDataSpec InvPolarizeGridsSpec InvSizeSpec GradedSpec

universe u v

/-- Entries of the projection from packed coordinates to the integral basis
used to measure the observables on this grid. -/
def PackedProjectionHeights {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {q : ℕ} {S : Set (Fin r → ℕ)}
    (P : GridModel b q S) (H : ℝ) : Prop :=
  ∀ j i, RationalEntryHeightAtMost (P.basis.basis.repr (gridBasis P j) i) H

/-- The original construction also controls the coordinates of its selected slot grid. -/
def polarizationWithGridBoundsStatement.{a,b} : Prop :=
  polarizationStatementWith.{a,b} fun P A C result =>
    GridBasisBounds P (Q A (C + 1)) ∧ PackedProjectionHeights P (Q A C) ∧ result

end LocalUniformity.InvPolarizeSpec
