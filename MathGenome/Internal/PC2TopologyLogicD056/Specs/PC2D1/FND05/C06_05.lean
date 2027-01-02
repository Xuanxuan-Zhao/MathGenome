import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.AffineNormalize

namespace PC2D1.FND05.Affine

/-- Output DNF over parameters only. Test code zero means ≤ 0,
and each positive code is the fixed divisor. -/
abbrev ParamDNF := List (List (ℕ × Term))

def evalParams (y : Env) (d : ParamDNF) : Prop :=
  ∃ c ∈ d, ∀ a ∈ c, test a.1 (value y a.2)

def Elimination : Prop :=
  ∃ eliminate : Formula → ParamDNF, Primrec eliminate ∧
    ∀ f y, evalParams y (eliminate f) ↔ ∃ x : ℤ, eval y x f

end PC2D1.FND05.Affine
