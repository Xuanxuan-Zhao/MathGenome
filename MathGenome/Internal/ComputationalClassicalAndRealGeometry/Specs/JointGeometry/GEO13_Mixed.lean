import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.RingTheory.Ideal.Span

namespace Specs.JointGeometry.GEO13

universe u

/-- The mixed infeasibility criterion of GEO13-C03-03. Each generator family
may be empty. The multiplicative closure contains the empty product. -/
def MixedInfeasibleIffCertificate : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n a b c d : ℕ}
    (g : Fin a → MvPolynomial (Fin n) R) (h : Fin b → MvPolynomial (Fin n) R)
    (u : Fin c → MvPolynomial (Fin n) R) (v : Fin d → MvPolynomial (Fin n) R),
    (¬ ∃ x : Fin n → R,
      (∀ j, 0 ≤ MvPolynomial.eval x (g j)) ∧
      (∀ j, 0 < MvPolynomial.eval x (h j)) ∧
      (∀ j, MvPolynomial.eval x (u j) ≠ 0) ∧
      (∀ j, MvPolynomial.eval x (v j) = 0)) ↔
    ∃ s ∈ Submonoid.closure (Set.range (Fin.append h u)),
      ∃ t ∈ generatedPreordering (Fin.append g h),
        ∃ i ∈ Ideal.span (Set.range v), s ^ 2 + t + i = 0

end Specs.JointGeometry.GEO13
