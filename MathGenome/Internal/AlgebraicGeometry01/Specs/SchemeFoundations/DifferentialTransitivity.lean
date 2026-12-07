import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf
import Mathlib.CategoryTheory.Abelian.Exact

/-! # Transitivity of relative Kähler differentials -/

open AlgebraicGeometry CategoryTheory Opposite
open Specs.SchemeFoundations.RelativeDifferentialSheaf

namespace Specs.SchemeFoundations.DifferentialTransitivity

universe u

/-- The transitivity sequence for a tower of schemes, with both maps determined
on universal differentials. The first formula is for the adjoint of the
pullback-source map. -/
def right_exact : Prop :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S),
    ∃ (left : (Scheme.Modules.pullback f).obj (relativeDifferentials g) ⟶
          relativeDifferentials (f ≫ g))
      (right : relativeDifferentials (f ≫ g) ⟶ relativeDifferentials f)
      (zero : left ≫ right = 0),
      (∀ (V : Y.Opens) (b : Γ(Y, V)),
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ left).val.app
          (op V) ((relativeDifferential g).d b) =
          (relativeDifferential (f ≫ g)).d (f.c.app (op V) b)) ∧
      (∀ (U : X.Opens) (b : Γ(X, U)),
        right.val.app (op U) ((relativeDifferential (f ≫ g)).d b) =
          (relativeDifferential f).d b) ∧
      (ShortComplex.mk left right zero).Exact ∧ Epi right

end Specs.SchemeFoundations.DifferentialTransitivity
