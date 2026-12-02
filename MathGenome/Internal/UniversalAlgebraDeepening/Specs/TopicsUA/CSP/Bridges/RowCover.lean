import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.Walks
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic

/-! The least strict saturated extensions of the row congruences (BL01). -/

namespace TopicsUA.CSP.Bridges.RowCoverSpec

open UniversalAlgebra

universe u v

/-- Each row congruence is proper and has a least compatible strict extension
saturated under that congruence in both entries. -/
def rowCongruencesIrreducible : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)]
      [∀ x, Nonempty (D x)] {n : ℕ} (f : DomainOperations D n) (T : Table D),
    WalksSpec.specialWNUFamily f →
      T.CriticalSpec (WalksSpec.domainAlgebras f) → T.SubdirectSpec →
      (∀ i : T.scope, T.RectangularAtSpec i) →
      (∀ i : T.scope, ¬ T.DummySpec i) →
      ∀ i : T.scope, ∃ θ : Congruence (WalksSpec.domainAlgebras f i.val),
        (∀ a b, θ a b ↔ T.sameColumnSpec i a b) ∧ Spec.IsIrreducible θ

end TopicsUA.CSP.Bridges.RowCoverSpec
