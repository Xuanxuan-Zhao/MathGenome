import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The bijection of quotient pairs in the first part of V215. -/

namespace TopicsUA.CSP.Bridges.FunctionalPolynomialSelfBridgeSpec

open UniversalAlgebra

universe u

/-- A PC self-bridge on the least extension induces an automorphism of the
pair algebra in the quotient. Its graph is the entire quotient bridge. -/
def quotient_selfBridge_is_graph : Prop :=
  ∀ {A : Type u} [Finite A] {n : Nat} {w : (Fin n → A) → A},
    OperationIdentitiesSpec.specialWNU w →
    let M := OperationIdentitiesSpec.algebra w
    ∀ {σ : Congruence M} {ω : Set (A × A)} {R : Set ((A × A) × (A × A))},
      Strong.StepsSpec.polynomialType σ →
      ∀ hω : Spec.IsLeastExtension σ ω,
        Spec.IsBridge σ σ R →
        Spec.leftProjection R = ω → Spec.rightProjection R = ω → Spec.IsReflexive R →
        let U := Spec.quotientPairMap σ σ '' ω
        let hU : IsSubuniverse (σ.quotientAlgebra.prod σ.quotientAlgebra) U :=
          (Spec.quotientPairMap σ σ).isSubuniverse_image hω.1.1
        ∃ e : AlgIso hU.algebra hU.algebra,
          Spec.quotientBridgeMap σ σ '' R =
            {z | ∃ p : U, z = (p.val, (e p).val)}

end TopicsUA.CSP.Bridges.FunctionalPolynomialSelfBridgeSpec
