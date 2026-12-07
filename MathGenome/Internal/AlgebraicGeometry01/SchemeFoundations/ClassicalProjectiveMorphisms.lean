import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeFoundations.ClassicalProjectiveMorphisms

/-- A morphism is classically projective if it factors through a closed
immersion into a single finite-dimensional projective space over its target. -/
def ClassicallyProjective {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ (RelativeProjectiveSpace.projectiveSpace S n).left),
    IsClosedImmersion i ∧ i ≫ (RelativeProjectiveSpace.projectiveSpace S n).hom = f

end SchemeFoundations.ClassicalProjectiveMorphisms
