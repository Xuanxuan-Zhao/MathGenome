import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Homomorphisms
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermSyntax

universe s x u v

namespace UniversalAlgebra.Hom

/-- Applying a homomorphism to a term value is evaluation under the composed assignment. -/
theorem map_eval {S : Signature.{s}} {X : Type x} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (h : Hom M N) (assignment : X → A) (t : Term S X) :
    h (Term.eval M assignment t) = Term.eval N (h ∘ assignment) t := by
  induction t with
  | var a => rfl
  | app σ children ih =>
    rw [Term.eval_app, Term.eval_app, h.map_op]
    exact congrArg (N.op σ) (funext ih)

end UniversalAlgebra.Hom
