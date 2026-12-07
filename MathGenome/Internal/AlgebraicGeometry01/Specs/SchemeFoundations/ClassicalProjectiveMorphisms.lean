import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.ClassicalProjectiveMorphisms

def ClassicallyProjectiveType := ∀ {X S : Scheme.{u}}, (X ⟶ S) → Prop

/-- The global projective-space factorization of GEO-01, Corollary 6.11. -/
def ClassicallyProjective : ClassicallyProjectiveType.{u} := fun {X S} f =>
  ∃ (n : ℕ) (i : X ⟶ (RelativeProjectiveSpace.projectiveSpace S n).left),
    IsClosedImmersion i ∧ i ≫ (RelativeProjectiveSpace.projectiveSpace S n).hom = f

end Specs.SchemeFoundations.ClassicalProjectiveMorphisms
