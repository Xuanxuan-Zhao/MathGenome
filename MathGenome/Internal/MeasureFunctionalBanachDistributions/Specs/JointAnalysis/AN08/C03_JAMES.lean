import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.DualBases

/-! AN08-C03-JAMES (paper.tex 7669–7683).

RawDualBases starts with unique ordered expansions and identifies the
continuous coordinates with the original coefficients. For the resulting
basis, BasisFacts takes the dual vectors in the closed coordinate span F.
It identifies shrinking with F = ⊤ and with vanishing restriction norms
on the closed tails (indices ≥ N after the first N terms). Bounded
completeness uses arbitrary coefficients and bounded norms of ordered sums.
The same dual basis witnesses both duality criteria. Reflexivity is
surjectivity of canonical evaluation. -/

namespace JointAnalysis.AN08.Bases.Spec
open ExpandedFA.P1
universe u v

def jamesType : Prop := DualBases.Spec.RawDualBases.{u,v}

def jamesForBasisType : Prop := DualBases.Spec.DualBases.{u,v}

end JointAnalysis.AN08.Bases.Spec
