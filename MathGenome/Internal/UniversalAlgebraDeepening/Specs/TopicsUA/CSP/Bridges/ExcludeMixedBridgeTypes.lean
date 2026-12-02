import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The least-extension restriction and exclusion of mixed bridge types in V216. -/

namespace TopicsUA.CSP.Bridges.ExcludeMixedBridgeTypesSpec

open UniversalAlgebra

universe s u v

/-- Restrict the two pair coordinates independently. -/
def restrictPairs {A : Type u} {B : Type v} (R : Set ((A × A) × (B × B)))
    (U : Set (A × A)) (V : Set (B × B)) : Set ((A × A) × (B × B)) :=
  R ∩ (U ×ˢ V)

def normalizeQuotientBridge : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {U : Set (A × A)} {V : Set (B × B)} {R : Set ((A × A) × (B × B))},
    Spec.IsLeastExtension σ U → Spec.IsLeastExtension τ V → Spec.IsBridge σ τ R →
    let α := Spec.quotientPairMap σ σ '' U
    let β := Spec.quotientPairMap τ τ '' V
    let Rq := Spec.quotientBridgeMap σ τ '' R
    let T := restrictPairs Rq α β
    Spec.IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence τ.quotientAlgebra) T ∧
      Spec.leftProjection T = α ∧ Spec.rightProjection T = β ∧
      Spec.diagonal T = Spec.diagonal Rq

def normalizedBridgeMap : Prop :=
  ∀ {A : Type u} {B : Type v} [Finite B] {m : ℕ}
    {w : (Fin m → A) → A} {v : (Fin m → B) → B}
    {σ : Congruence (OperationIdentitiesSpec.algebra w)}
    {τ : Congruence (OperationIdentitiesSpec.algebra v)}
    {U : Set (A × A)} {V : Set (B × B)} {R : Set ((A × A) × (B × B))},
    OperationIdentitiesSpec.specialWNU v →
    ∀ (hU : Spec.IsLeastExtension σ U) (hV : Spec.IsLeastExtension τ V),
    Spec.IsBridge σ τ R → Strong.StepsSpec.polynomialType τ →
    let α := Spec.quotientPairMap σ σ '' U
    let β := Spec.quotientPairMap τ τ '' V
    let T := restrictPairs (Spec.quotientBridgeMap σ τ '' R) α β
    let hα := (Spec.quotientPairMap σ σ).isSubuniverse_image hU.1.1
    let hβ := (Spec.quotientPairMap τ τ).isSubuniverse_image hV.1.1
    Spec.commonLeft T = {z | z.1 ∈ β ∧ z.2 = z.1} ∧
    ∃ (g : Hom hα.algebra hβ.algebra) (f : Hom σ.quotientAlgebra τ.quotientAlgebra),
      Function.Surjective g ∧ Function.Surjective f ∧
      T = {z | ∃ p : α, z = (p.val, (g p).val)} ∧
      (∀ a (ha : (a, a) ∈ α), (g ⟨(a, a), ha⟩).val = (f a, f a)) ∧
      Spec.diagonal T = {z | z.2 = f z.1}

def bridge_linear_iff : Prop :=
  ∀ {A : Type u} {B : Type v} [Finite A] [Finite B] {m : ℕ}
    {w : (Fin m → A) → A} {v : (Fin m → B) → B}
    {σ : Congruence (OperationIdentitiesSpec.algebra w)}
    {τ : Congruence (OperationIdentitiesSpec.algebra v)}
    {R : Set ((A × A) × (B × B))},
    OperationIdentitiesSpec.specialWNU w → OperationIdentitiesSpec.specialWNU v →
    Spec.IsIrreducible σ → Spec.IsIrreducible τ → Spec.IsBridge σ τ R →
    (Strong.StepsSpec.linear σ ↔ Strong.StepsSpec.linear τ)

end TopicsUA.CSP.Bridges.ExcludeMixedBridgeTypesSpec
