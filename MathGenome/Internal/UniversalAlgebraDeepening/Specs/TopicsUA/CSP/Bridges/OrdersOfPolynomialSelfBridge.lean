import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! Identity and transposition graphs of PC self-bridges on the least extension (V215). -/

namespace TopicsUA.CSP.Bridges.OrdersOfPolynomialSelfBridgeSpec

open UniversalAlgebra

universe u

/-- The entire quotient bridge is the graph of one fixed order of the two coordinates
on the quotient image of the least stable extension. -/
def quotient_selfBridge_eq_identity_or_swap : Prop :=
  ∀ {A : Type u} [Finite A] {n : Nat} {w : (Fin n → A) → A},
    OperationIdentitiesSpec.specialWNU w →
    let M := OperationIdentitiesSpec.algebra w
    ∀ {σ : Congruence M} {ω : Set (A × A)} {R : Set ((A × A) × (A × A))},
      Strong.StepsSpec.polynomialType σ →
      Spec.IsLeastExtension σ ω →
      Spec.IsBridge σ σ R → Spec.leftProjection R = ω →
      Spec.rightProjection R = ω → Spec.IsReflexive R →
      let U := Spec.quotientPairMap σ σ '' ω
      let Rq := Spec.quotientBridgeMap σ σ '' R
      Rq = {z | z.1 ∈ U ∧ z.2 = z.1} ∨
      Rq = {z | z.1 ∈ U ∧ z.2 = z.1.swap}

end TopicsUA.CSP.Bridges.OrdersOfPolynomialSelfBridgeSpec
