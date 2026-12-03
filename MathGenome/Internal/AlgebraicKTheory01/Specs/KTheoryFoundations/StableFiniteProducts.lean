import Mathlib.Algebra.DirectSum.Basic
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.AbsoluteKOne

/-! The coordinate isomorphism for the first K-group of a finite product (B08). -/

universe u v

namespace KTheoryFoundations.Specs.FiniteProducts

open scoped DirectSum

/-- The isomorphism to the direct sum is induced by the unital ring projections. -/
def KOneFiniteProducts : Prop :=
  ∀ {ι : Type u} (R : ι → Type v) [∀ j, Ring (R j)] [Finite ι],
    ∃ e : Additive (AbsoluteKOne.KOne (∀ j, R j)) ≃+
        ⨁ j, Additive (AbsoluteKOne.KOne (R j)),
      ∀ x j, e x j = AbsoluteKOne.mapAdditive (Pi.evalRingHom R j) x

end KTheoryFoundations.Specs.FiniteProducts
