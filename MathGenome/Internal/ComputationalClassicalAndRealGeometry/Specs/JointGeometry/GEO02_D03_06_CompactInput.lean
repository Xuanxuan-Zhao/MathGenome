import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_ValidateInput

namespace Specs.JointGeometry.ReplacementReduction

open BinaryModel

/-- Renumber positive records by first occurrence across rule sides and queries. -/
def compactInput (a : ReplacementInput) : ReplacementInput :=
  let alphabet := letters a
  ⟨alphabet.length, a.rules.map fun (u, v) => (renumber alphabet u, renumber alphabet v),
    renumber alphabet a.left, renumber alphabet a.right⟩

def CompactInputType := ReplacementInput → ReplacementInput

/-- A total transducer with specified behavior on the validation stage's outputs. -/
def CompactInputTime : Prop :=
  ∀ d : ℕ, ∃ f : Bits → Bits,
    PolyTimeComputable f ∧ f [] = [] ∧
      ∀ a : ReplacementInput, a.HasBoundedSides d →
        f (encodeReplacement a) = withUnaryArity (compactInput a)

end Specs.JointGeometry.ReplacementReduction
