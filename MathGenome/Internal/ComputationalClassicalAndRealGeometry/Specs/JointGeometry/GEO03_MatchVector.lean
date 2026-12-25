import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Field.Rat

namespace Specs.JointGeometry.GEO03

/-- A nonisotropic vector defines an isometric reflection. The associated pairing
is the symmetric bilinear form normalized by (B(x,x)=Q(x)). -/
def reflectionSpec : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℚ E] (Q : QuadraticForm ℚ E) (w : E),
    Q w ≠ 0 →
      ∃ s : Q.IsometryEquiv Q, ∀ x : E,
        s x = x - (2 * QuadraticMap.associated Q x w / Q w) • w

/-- Two vectors of the same nonzero quadratic value can be matched by an
isometry of their common rational quadratic space. -/
def matchVectorSpec : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℚ E] (Q : QuadraticForm ℚ E) (u v : E),
    Q u = Q v → Q u ≠ 0 → ∃ s : Q.IsometryEquiv Q, s u = v

end Specs.JointGeometry.GEO03
