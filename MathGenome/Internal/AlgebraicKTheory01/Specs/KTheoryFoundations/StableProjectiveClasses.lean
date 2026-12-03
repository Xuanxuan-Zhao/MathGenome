import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero

/-! Statements of A03 for the projective Grothendieck group of a unital ring. -/

universe u v w

namespace KTheoryFoundations.Specs

open MulOpposite

/-- Every class is a difference with a finite free module in the second term. -/
def ExistsSubFree : Prop :=
  ∀ (R : Type u) [Ring R] (x : KZero R),
    ∃ (P : FiniteProjective.{u,u} R) (n : ℕ), x = KZero.of P - KZero.of (freeColumns R n)

/-- Equality in the group completion is isomorphism after adding a common finite free module. -/
def OfEqIffStableIso : Prop :=
  ∀ {R : Type u} [Ring R] (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R),
    KZero.of P = KZero.of Q ↔
      ∃ m : ℕ, Nonempty ((P.obj × (Fin m → R)) ≃ₗ[Rᵐᵒᵖ] (Q.obj × (Fin m → R)))

/-- The free class defines an injection from the integers exactly for rings with
invariant basis number on finite free right modules. -/
def FreeClassHomInjectiveIff : Prop :=
  ∀ (R : Type u) [Ring R], Function.Injective (KZero.freeClassHom R) ↔
    ∀ i j : ℕ, ((Fin i → R) ≃ₗ[Rᵐᵒᵖ] (Fin j → R)) → i = j

end KTheoryFoundations.Specs
