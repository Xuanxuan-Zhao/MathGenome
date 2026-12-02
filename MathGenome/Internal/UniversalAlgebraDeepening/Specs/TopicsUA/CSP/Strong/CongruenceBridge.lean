import Mathlib.Logic.Relation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic

namespace TopicsUA.CSP.Strong.CongruenceBridgeSpec

open UniversalAlgebra

universe s u

/-- The bridge assertion of SA13, for the ambient algebra. It applies in any
finitary signature, including the signature with just the designated special
weak near-unanimity operation. -/
def existsBridgeOfInfEq : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {σ τ ω : Congruence M},
    Bridges.Spec.IsIrreducible σ → Bridges.Spec.IsIrreducible τ →
    ω ⊓ σ = ω ⊓ τ → ω ⊓ σ ≠ ω →
    ∃ R : Set ((A × A) × (A × A)),
      Bridges.Spec.IsBridge σ τ R ∧
        Bridges.Spec.diagonal R = {p | Relation.Comp σ τ p.1 p.2}

end TopicsUA.CSP.Strong.CongruenceBridgeSpec
