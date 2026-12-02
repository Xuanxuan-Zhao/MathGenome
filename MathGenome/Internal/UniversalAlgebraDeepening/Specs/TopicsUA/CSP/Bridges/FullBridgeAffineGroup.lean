import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.FullBridgePolynomialContext

/-! Independent statement of the affine structure theorem for a full normalized self-bridge. -/

namespace TopicsUA.CSP.Bridges.FullBridgeAffineGroupSpec

universe u

def affineGroup : Prop :=
  ∀ {A : Type u} [Finite A] [Nonempty A] {m : ℕ} {w : (Fin m → A) → A}
    {R : Set ((A × A) × (A × A))},
    3 ≤ m → OperationIdentitiesSpec.specialWNU w →
    FullBridgePolynomialContextSpec.fullBridgeRelation w R →
    ∃ G : AddCommGroup A,
      letI : AddCommGroup A := G
      (∀ x : Fin m → A, w x = ∑ i, x i) ∧
        ∀ a b c d : A, ((a, b), (c, d)) ∈ R ↔ a - b = c - d

end TopicsUA.CSP.Bridges.FullBridgeAffineGroupSpec
