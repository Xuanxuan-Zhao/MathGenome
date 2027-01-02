import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ArithCodes

namespace PC2D1.FND04.ArithCodes
open Arithmetic SyntaxCodes HilbertSyntax

def Spec.insertAgreement : Prop := ∀ (P : List ℕ) x (r : Tm P),
    (∀ t : Tm P, insertCode P (x,term r) (term t) = term (t.subst (FOL.single x r))) ∧
    (∀ a : Fm P, ∃ b : Fm P, insertCode P (x,term r) (form a) = form b ∧ (a.inst x r).Alpha b) ∧
    (r.varFinset = ∅ → ∀ k, insertCode P (x,term r) k = SyntaxCodes.subst P (x,term r) k)

end PC2D1.FND04.ArithCodes
