import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveMorphisms
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Stability of the global projective-space factorization in GEO-01, Corollary 6.11. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)

universe u

namespace Specs.SchemeFoundations.ProjectiveMorphismCalculus

def properStatement : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), ClassicallyProjective f → IsProper f

def compositionStatement : Prop :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S),
    ClassicallyProjective f → ClassicallyProjective g → ClassicallyProjective (f ≫ g)

def baseChangeStatement : Prop :=
  ∀ {X S T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : P ⟶ X} {q : P ⟶ T},
    IsPullback p q f g → ClassicallyProjective f → ClassicallyProjective q

end Specs.SchemeFoundations.ProjectiveMorphismCalculus
