import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LinkedAbsorber

/-! Independent specifications for the endpoint relations in CS15. -/

namespace TopicsUA.CSP.CyclicEndpointRelationsSpec

open UniversalAlgebra AbsorptionSpec CyclicObstructionSpec LinkedAbsorberSpec

universe s u v

def linkedOfFork : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} [Nonempty B]
    {M : Algebra S A} {N : Algebra S B} {P : Set (A × B)},
    compatible M N P → subdirect P → N.IsSimple →
    (∃ a b c, b ≠ c ∧ (a, b) ∈ P ∧ (a, c) ∈ P) → linked P

def endpointPairsLinked : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {p n : ℕ}
    {M : Algebra S A} {R : Set (Fin p → A)},
    Obstruction M R → M.IsSimple → 0 < n → ∀ (h : n + 1 ≤ p),
    linked (endpoints R h)

def restrictedEndpointProperties : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {p n : ℕ}
    {M : Algebra S A} {R : Set (Fin p → A)} {I : Set A}
    (hR : Obstruction M R),
    M.IsSimple → 0 < n → ∀ (h : n + 1 ≤ p),
    minimalAbsorber M I →
    (∀ a : Fin n → A, (∀ i, a i ∈ I) → a ∈ prefixSet R (by omega : n ≤ p)) →
    ∀ (hP : compatible M M (endpoints R h)),
      absorbs hP.algebra (Subtype.val ⁻¹' restrictedEndpoints R h I) ∧
      linked (relationOnProjections (restrictedEndpoints R h I)) ∧
      absorbs M (Prod.fst '' restrictedEndpoints R h I) ∧
      absorbs M (Prod.snd '' restrictedEndpoints R h I) ∧
      I ⊆ Prod.fst '' restrictedEndpoints R h I ∧ I ⊆ Prod.snd '' restrictedEndpoints R h I

def restrictedEndpointEdges : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] {p n : ℕ}
    {M : Algebra S A} {R : Set (Fin p → A)} {I : Set A},
    Obstruction M R → 0 < n → ∀ (h : n + 1 ≤ p),
    minimalAbsorber M I → I ≠ Set.univ →
    (∀ a : Fin n → A, (∀ i, a i ∈ I) → a ∈ prefixSet R (by omega : n ≤ p)) →
    ∃ J J' : Set A, minimalAbsorber M J ∧ minimalAbsorber M J' ∧ J ≠ I ∧ J' ≠ I ∧
      (restrictedEndpoints R h I ∩ (I ×ˢ J)).Nonempty ∧
      (restrictedEndpoints R h I ∩ (J' ×ˢ I)).Nonempty

end TopicsUA.CSP.CyclicEndpointRelationsSpec
