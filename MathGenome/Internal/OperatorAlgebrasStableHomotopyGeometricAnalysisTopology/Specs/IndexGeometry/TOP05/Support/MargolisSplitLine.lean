import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisQuotient

namespace IndexGeometry.TOP05.MargolisSplitLineSpec
open MargolisLineSpec MargolisLine Periodic

def result : Prop :=
  ∀ {p : ℕ}, p.Prime → ∀ {A : Steenrod p} {C : Set (Op p)} {x : Op p} {r : ℕ},
    FiniteHopf A C → MargolisQuotientSpec.choice A C x r →
    ∀ {M : Representation A}, Finite M.I → ∀ {D : ℕ}, 0 < D → Tests M D →
    r*x.1 < 2*D → ∀ R : Minimal M,
    ((∃ j, x.2.val = ([],[j])) ∨
      (∃ s t : ℕ, s < t ∧ x.2.val = (List.replicate (p^s) t,[]))) →
    ∃ L : ℤ, (r:ℤ)*x.1 < L ∧ Line (red R C) L

end IndexGeometry.TOP05.MargolisSplitLineSpec
