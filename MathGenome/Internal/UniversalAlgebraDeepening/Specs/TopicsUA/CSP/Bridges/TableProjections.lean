import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Composition
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.RowCover

namespace TopicsUA.CSP.Bridges.TableProjectionsSpec

open UniversalAlgebra Spec

universe s u v w

/-- Matching the middle pair composes the bridges and their exact diagonal relations.
The middle row congruence has its least strict saturated compatible extension by BL01. -/
def composition : Prop :=
  ∀ {S : UniversalAlgebra.Signature.{s}} {A : Type u} {B : Type v} {C : Type w}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}
    {σ : Congruence M} {τ : Congruence N} {η : Congruence P}
    {R : Set ((A × A) × (B × B))} {Q : Set ((B × B) × (C × C))},
    IsBridge σ τ R → IsBridge τ η Q → IsIrreducible τ →
      IsBridge σ η (SetRel.comp R Q) ∧
        diagonal (SetRel.comp R Q) = SetRel.comp (diagonal R) (diagonal Q)

/-- The binary projection at distinct coordinates of the table is the exact
diagonal of a bridge between their row congruences. -/
def tableProjection : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)]
    [∀ x, Nonempty (D x)] {n : ℕ} (f : DomainOperations D n) (T : Table D),
    WalksSpec.specialWNUFamily f →
    T.CriticalSpec (WalksSpec.domainAlgebras f) → T.SubdirectSpec →
    (∀ i : T.scope, T.RectangularAtSpec i) → (∀ i : T.scope, ¬ T.DummySpec i) →
    ∀ i j : T.scope, i ≠ j →
      ∃ (σ : Congruence (WalksSpec.domainAlgebras f i.val))
        (τ : Congruence (WalksSpec.domainAlgebras f j.val))
        (R : Set ((D i.val × D i.val) × (D j.val × D j.val))),
        (∀ a b, σ a b ↔ T.sameColumnSpec i a b) ∧
        (∀ a b, τ a b ↔ T.sameColumnSpec j a b) ∧
        IsBridge σ τ R ∧ diagonal R = {ab | T.binarySpec i j ab.1 ab.2}

end TopicsUA.CSP.Bridges.TableProjectionsSpec
