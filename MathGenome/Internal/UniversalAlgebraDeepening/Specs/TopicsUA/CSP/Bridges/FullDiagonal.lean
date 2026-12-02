import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.RowCover

/-! The constraint bridge graph and the full-diagonal conclusion of BL03. -/

namespace TopicsUA.CSP.Bridges.FullDiagonalSpec

open UniversalAlgebra

universe u v

variable {V : Type v} {D : V → Type u} {n : ℕ}

/-- Two constraint occurrences admit a reflexive bridge between their row
congruences at a shared variable. -/
def hasReflexiveRowBridge (f : DomainOperations D n) (I : TableInstance D)
    (k l : I.Index) : Prop :=
  ∃ (x : V) (hk : x ∈ (I.table k).scope) (hl : x ∈ (I.table l).scope)
    (σ τ : Congruence (WalksSpec.domainAlgebras f x))
    (R : Set ((D x × D x) × (D x × D x))),
    (∀ a b, σ a b ↔ (I.table k).sameColumnSpec ⟨x, hk⟩ a b) ∧
    (∀ a b, τ a b ↔ (I.table l).sameColumnSpec ⟨x, hl⟩ a b) ∧
    Spec.IsBridge σ τ R ∧ Spec.IsReflexive R

/-- The undirected graph on constraint occurrences joined by such bridges. -/
def bridgeGraph (f : DomainOperations D n) (I : TableInstance D) : SimpleGraph I.Index :=
  SimpleGraph.fromRel (hasReflexiveRowBridge f I)

/-- Every row congruence in the instance admits a self-bridge with full diagonal. -/
def fullDiagonal : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} (f : DomainOperations D n) (I : TableInstance D),
    WalksSpec.specialWNUFamily f →
    I.CycleConsistentSpec → I.LinkedSpec →
    (∀ k : I.Index, (I.table k).CriticalSpec (WalksSpec.domainAlgebras f)) →
    (∀ (k : I.Index) (i : (I.table k).scope), (I.table k).RectangularAtSpec i) →
    (∀ (k : I.Index) (i : (I.table k).scope), ¬ (I.table k).DummySpec i) →
    (bridgeGraph f I).Connected →
    ∀ (k : I.Index) (i : (I.table k).scope),
      ∃ (θ : Congruence (WalksSpec.domainAlgebras f i.val))
        (R : Set ((D i.val × D i.val) × (D i.val × D i.val))),
        (∀ a b, θ a b ↔ (I.table k).sameColumnSpec i a b) ∧
        Spec.IsBridge θ θ R ∧ Spec.HasFullDiagonal R

end TopicsUA.CSP.Bridges.FullDiagonalSpec
