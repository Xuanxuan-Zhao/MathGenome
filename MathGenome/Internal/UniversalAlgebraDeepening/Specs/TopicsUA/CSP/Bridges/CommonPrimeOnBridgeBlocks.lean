import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

/-! The common prime field on the blocks of the quotient relation in V202. -/

namespace TopicsUA.CSP.Bridges.CommonPrimeOnBridgeBlocksSpec

open UniversalAlgebra

universe u

/-- The block through an element of a carrier with equivalence relation `U`. -/
abbrev Block {Q : Type u} (U : Set (Q × Q)) (q : Q) :=
  {a : Q // (q, a) ∈ U}

/-- The operation and the normalized bridge on each individual block. -/
def BlockEquations {Q : Type u} {m : ℕ} (w : (Fin m → Q) → Q)
    (U : Set (Q × Q)) (N : Set ((Q × Q) × (Q × Q)))
    (q : Q) [AddCommGroup (Block U q)] : Prop :=
  (∀ x : Fin m → Block U q, w (fun i => (x i).val) = (∑ i, x i : Block U q).val) ∧
    ∀ a b c d : Block U q, ((a.val, b.val), (c.val, d.val)) ∈ N ↔ a - b = c - d

def commonPrime : Prop :=
  ∀ {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (OperationIdentitiesSpec.algebra w))
    (ω : Set (A × A)) (R : Set ((A × A) × (A × A))),
    OperationIdentitiesSpec.specialWNU w →
    Spec.IsLeastExtension σ ω → Equivalence (fun a b => (a, b) ∈ ω) →
    Spec.IsBridge σ σ R → Spec.leftProjection R = ω → ω ⊆ Spec.diagonal R →
    let U := Spec.quotientPairMap σ σ '' ω
    let N := Spec.commonRight (Spec.quotientBridgeMap σ σ '' R)
    ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
      ∀ q : Quotient σ.toSetoid, ∃ G : AddCommGroup (Block U q),
        letI : AddCommGroup (Block U q) := G
        Nonempty (Module (ZMod p) (Block U q)) ∧
          BlockEquations (σ.quotientAlgebra.op ()) U N q

end TopicsUA.CSP.Bridges.CommonPrimeOnBridgeBlocksSpec
