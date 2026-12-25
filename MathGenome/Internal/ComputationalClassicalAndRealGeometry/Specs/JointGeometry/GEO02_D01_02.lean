import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_InvariantDefs
import Mathlib.Algebra.CharP.Defs

namespace Specs.GEO02.D01_02

open JointGeometry.GEO02.Invariants MvPolynomial

universe u v

/-- The fixed algebra is generated over the scalar field by the fixed forms
of degrees at most the order of the group. -/
def noetherDegreeBound : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G]
    {effective : JointGeometry.EffectiveField k}
    (input : MatrixGroupInput k n G effective) {p : ℕ} [CharP k p],
    letI : Fintype G := input.fintype
    (p = 0 ∨ Fintype.card G < p) →
      Algebra.adjoin k {f : MvPolynomial (Fin n) k |
        f ∈ fixedSubalgebra input.representation ∧
          ∃ d : ℕ, d ≤ Fintype.card G ∧ f.IsHomogeneous d} =
        fixedSubalgebra input.representation

end Specs.GEO02.D01_02
