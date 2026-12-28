import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

universe u

namespace Specs.JointFoundations.FND01

/-- FND01-D03-03. The algebra structure specifies the base embedding. -/
def existsAlgebraicClosure : Prop :=
  ∀ (F : Type u) [Field F], ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
    Function.Injective (algebraMap F K) ∧
    Algebra.IsAlgebraic F K ∧
    ∀ p : Polynomial K, 0 < p.degree → ∃ x : K, p.IsRoot x

end Specs.JointFoundations.FND01
