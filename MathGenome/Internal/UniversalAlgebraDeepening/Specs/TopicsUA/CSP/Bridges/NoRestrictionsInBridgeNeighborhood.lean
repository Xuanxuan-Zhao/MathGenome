import Mathlib.Logic.Relation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! V203, the exclusion of proper restrictions in a linked bridge neighborhood. -/

namespace TopicsUA.CSP.Bridges.Spec

open UniversalAlgebra

universe u

/-- Undirected paths in a binary relation can traverse a pair in either order. -/
def NeighborhoodConnected {A : Type u} (ω : Set (A × A)) : Prop :=
  ∀ a b, Relation.ReflTransGen (Relation.SymmGen fun x y => (x, y) ∈ ω) a b

def noRestrictionsInBridgeNeighborhoodType : Prop :=
  ∀ {A : Type u} [Finite A] [Nonempty A] {n : Nat} {w : (Fin n → A) → A}
    {R : Set ((A × A) × (A × A))} {ω : Set (A × A)},
    let M := OperationIdentitiesSpec.algebra w
    OperationIdentitiesSpec.specialWNU w →
    AbsorptionSpec.compatible (M.prod M) (M.prod M) R →
    IsReflexive R →
    (∀ a b c d, ((a, b), (c, d)) ∈ R → (a = b ↔ c = d)) →
    leftProjection R = ω →
    rightProjection R = ω →
    (∀ a b, (a, b) ∈ ω →
      ((a, b), (a, b)) ∈ R ∧ ((a, a), (b, b)) ∈ R ∧ ((b, b), (a, a)) ∈ R) →
    NeighborhoodConnected ω →
    CentersSpec.noProperBinaryAbsorber M ∧ CentersSpec.noProperCenter M ()

end TopicsUA.CSP.Bridges.Spec
