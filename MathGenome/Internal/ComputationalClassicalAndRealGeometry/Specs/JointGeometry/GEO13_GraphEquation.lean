import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax

namespace Specs.GEO13_GraphEquation

open JointGeometry.OrderedRing

/-- The graph of a scalar semialgebraic function satisfies a nonzero polynomial equation,
with the output as the final coordinate. -/
def GraphEquation : Prop :=
  ∀ {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}
    {S : Set (Fin n → F)} (f : S → F),
    IsSemialgebraicMap (fun x (_ : Fin 1) => f x) →
      ∃ P : MvPolynomial (Fin (n + 1)) F, P ≠ 0 ∧
        ∀ x : S, MvPolynomial.eval (Fin.snoc x.val (f x)) P = 0

end Specs.GEO13_GraphEquation
