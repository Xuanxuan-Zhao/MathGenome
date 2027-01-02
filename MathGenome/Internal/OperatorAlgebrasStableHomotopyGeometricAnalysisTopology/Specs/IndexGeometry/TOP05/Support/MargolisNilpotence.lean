import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisQuotient

namespace IndexGeometry.TOP05.MargolisNilpotenceSpec
open MargolisLineSpec MargolisLine MargolisLine.Periodic

/-- Only the two chain operators enter the recursion defining a tower.
This formulation includes the canonical cyclic extension. -/
def result : Prop :=
  ∀ {p : ℕ}, p.Prime → ∀ {A : Steenrod p} {C : Set (Op p)} {x : Op p} {r : ℕ},
    FiniteHopf A C → MargolisQuotientSpec.choice A C x r →
    ∀ {M : Representation A}, Finite M.I → ∀ {D : ℕ}, 0 < D → Tests M D →
    r * x.1 < 2 * D → ∀ (R : Minimal M) {t s : ℕ}, 0 < t → t ≤ s →
    x.2.val = (List.replicate (p^s) t, []) → r = p →
    Cyclic A (Exterior.rest C x) C x (r-1) →
    ∀ E : Extension (red R (Exterior.rest C x)) (red R C) (shift x 1) (shift x (r-1)),
    (∀ i, E.first.x i = op (R.P i).toRepresentation x 1) →
    (∀ i, E.second.x i = op (R.P i).toRepresentation x (r-1)) →
    E.Conilpotent

end IndexGeometry.TOP05.MargolisNilpotenceSpec
