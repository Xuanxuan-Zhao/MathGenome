import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions

/-! Transport along bridge paths for V208. -/

namespace TopicsUA.CSP.BridgePathsSpec

open UniversalAlgebra CrucialInstanceSpec

universe u v

section
variable {V : Type v} {D : V → Type u} {n : ℕ}

local notation "A" => WalksSpec.domainAlgebras

/-- In a cycle-consistent bridge-connected instance of critical tables, any two
table occurrences meeting at a variable have a reflexive bridge there. -/
def reflexiveBridgeAtSharedVariable : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} (f : DomainOperations D n) (I : TableInstance D),
    WalksSpec.specialWNUFamily f →
    I.CycleConsistentSpec → bridgeConnected I (A f) →
    (∀ k : I.Index, (I.table k).CriticalSpec (A f)) →
    ∀ (k l : I.Index) (x : V) (hk : x ∈ (I.table k).scope) (hl : x ∈ (I.table l).scope),
      reflexiveBridgeAt I (A f) k l x hk hl

/-- Each incidence walk is contained in the diagonal of a bridge between the
row congruences at its designated endpoint table coordinates. -/
def bridgeContainingWalk : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} (f : DomainOperations D n) (I : TableInstance D),
    WalksSpec.specialWNUFamily f →
    I.CycleConsistentSpec → bridgeConnected I (A f) →
    (∀ k : I.Index, (I.table k).CriticalSpec (A f)) →
    ∀ (k l : I.Index) (x y : V)
      (hx : x ∈ (I.table k).scope) (hy : y ∈ (I.table l).scope) (p : I.Walk x y),
      ∃ (σ : Congruence (A f x)) (τ : Congruence (A f y))
        (R : Set ((D x × D x) × (D y × D y))),
        isRowCongruence (I.table k) (A f) ⟨x, hx⟩ σ ∧
        isRowCongruence (I.table l) (A f) ⟨y, hy⟩ τ ∧
        Bridges.Spec.IsBridge σ τ R ∧
        ∀ a b, p.relSpec a b → (a, b) ∈ Bridges.Spec.diagonal R

/-- In the linked case every table coordinate has a full-diagonal self-bridge. -/
def fullDiagonalRowSelfBridge : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} (f : DomainOperations D n) (I : TableInstance D),
    WalksSpec.specialWNUFamily f →
    I.CycleConsistentSpec → bridgeConnected I (A f) →
    (∀ k : I.Index, (I.table k).CriticalSpec (A f)) →
    I.LinkedSpec →
    ∀ (k : I.Index) (i : (I.table k).scope),
      ∃ (σ : Congruence (A f i.val))
        (R : Set ((D i.val × D i.val) × (D i.val × D i.val))),
        isRowCongruence (I.table k) (A f) i σ ∧
        Bridges.Spec.IsBridge σ σ R ∧ Bridges.Spec.HasFullDiagonal R

end

end TopicsUA.CSP.BridgePathsSpec
