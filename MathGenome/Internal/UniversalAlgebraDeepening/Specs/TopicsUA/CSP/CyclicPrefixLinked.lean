import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicEndpointRelations

/-! The linked prefix extension and the next rectangle invariant in CS15. -/

namespace TopicsUA.CSP.CyclicPrefixLinkedSpec

open UniversalAlgebra AbsorptionSpec CyclicObstructionSpec

universe s u

/-- At a step with both prefix invariants, the next prefix is a linked extension. -/
def prefixExtensionLinked : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {p n : ℕ}
    {M : Algebra S A} {R : Set (Fin p → A)} {I : Set A}
    (hR : Obstruction M R),
      M.IsSimple → commonTaylor M M → 0 < n → ∀ (h : n + 1 ≤ p),
      minimalAbsorber M I →
      minimalRectangle hR.subuniverse (Nat.le_trans (Nat.le_succ n) h) (fun _ => I) →
      rectangleInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h) →
      linked (nextPrefixRelation R h)

/-- A linked extension propagates the rectangle invariant to the next prefix. -/
def nextPrefixRectangleInvariant : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] {p n : ℕ}
    {M : Algebra S A} {R : Set (Fin p → A)} (hR : Obstruction M R),
      commonTaylor M M → ∀ (h : n + 1 ≤ p),
      rectangleInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h) →
      linked (nextPrefixRelation R h) → rectangleInvariant hR.subuniverse h

end TopicsUA.CSP.CyclicPrefixLinkedSpec
