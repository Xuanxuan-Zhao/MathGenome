import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! Type and quotient isomorphism transport along a bridge (V216). -/

namespace TopicsUA.CSP.Bridges.BridgeTypeTransportSpec

open UniversalAlgebra

universe u v

/-- A bridge between irreducible congruences preserves both bridge types. -/
def bridge_preserves_type : Prop :=
  ∀ {A : Type u} {B : Type v} [Finite A] [Finite B] {m : ℕ}
    {w : (Fin m → A) → A} {v : (Fin m → B) → B}
    {σ : Congruence (OperationIdentitiesSpec.algebra w)}
    {τ : Congruence (OperationIdentitiesSpec.algebra v)}
    {R : Set ((A × A) × (B × B))},
    OperationIdentitiesSpec.specialWNU w → OperationIdentitiesSpec.specialWNU v →
    Spec.IsIrreducible σ → Spec.IsIrreducible τ → Spec.IsBridge σ τ R →
    (Strong.StepsSpec.linear σ ↔ Strong.StepsSpec.linear τ) ∧
      (Strong.StepsSpec.polynomialType σ ↔ Strong.StepsSpec.polynomialType τ)

/-- In PC type the quotient diagonal gives an isomorphism. When the original
projections are least extensions, the entire quotient bridge uses this same isomorphism
with one fixed order of the coordinates. -/
def bridge_polynomial_quotient_iso : Prop :=
  ∀ {A : Type u} {B : Type v} [Finite A] [Finite B] {m : ℕ}
    {w : (Fin m → A) → A} {v : (Fin m → B) → B}
    {σ : Congruence (OperationIdentitiesSpec.algebra w)}
    {τ : Congruence (OperationIdentitiesSpec.algebra v)}
    {R : Set ((A × A) × (B × B))},
    OperationIdentitiesSpec.specialWNU w → OperationIdentitiesSpec.specialWNU v →
    Spec.IsIrreducible σ → Strong.StepsSpec.polynomialType τ → Spec.IsBridge σ τ R →
    let Rq := Spec.quotientBridgeMap σ τ '' R
    let U := Strong.StepsSpec.leastExtension σ
    let V := Strong.StepsSpec.leastExtension τ
    let α := Spec.quotientPairMap σ σ '' U
    ∃ e : AlgIso σ.quotientAlgebra τ.quotientAlgebra,
      Spec.diagonal Rq = {z | z.2 = e z.1} ∧
      (Spec.leftProjection R = U → Spec.rightProjection R = V →
        (Rq = {z | z.1 ∈ α ∧ z.2 = (e z.1.1, e z.1.2)} ∨
         Rq = {z | z.1 ∈ α ∧ z.2 = (e z.1.2, e z.1.1)}))

end TopicsUA.CSP.Bridges.BridgeTypeTransportSpec
