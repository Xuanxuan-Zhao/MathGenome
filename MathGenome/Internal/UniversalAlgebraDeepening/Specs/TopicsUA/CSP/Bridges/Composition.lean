import Mathlib.Basic.Rel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic

/-! Bridge composition and the reflexive self-bridge on a least extension. -/

namespace TopicsUA.CSP.Bridges.Spec

open UniversalAlgebra

universe s u v w

def bridgeCompType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}
    {σ : Congruence M} {τ : Congruence N} {η : Congruence P}
    {R : Set ((A × A) × (B × B))} {T : Set ((B × B) × (C × C))}
    (_ : IsBridge σ τ R) (_ : IsBridge τ η T) {U : Set (B × B)},
    IsLeastExtension τ U → IsBridge σ η (SetRel.comp R T)

def diagonal_compType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}
    {σ : Congruence M} {τ : Congruence N} {η : Congruence P}
    {R : Set ((A × A) × (B × B))} {T : Set ((B × B) × (C × C))},
    IsBridge σ τ R → IsBridge τ η T →
      diagonal (SetRel.comp R T) = SetRel.comp (diagonal R) (diagonal T)

def extensionSelfBridgeType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Congruence M → Set (A × A) → Set ((A × A) × (A × A))

def extensionSelfBridge {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M) (U : Set (A × A)) :
    Set ((A × A) × (A × A)) :=
  {p | p.1 ∈ U ∧ p.2 ∈ U ∧ σ p.1.1 p.2.1 ∧ σ p.1.2 p.2.2}

def reflexiveSelfBridgeType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {σ : Congruence M} {U : Set (A × A)}, IsLeastExtension σ U →
    IsBridge σ σ (extensionSelfBridge σ U) ∧ IsReflexive (extensionSelfBridge σ U)

end TopicsUA.CSP.Bridges.Spec
