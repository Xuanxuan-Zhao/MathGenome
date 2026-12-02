import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalImages

/-! Independent specifications for the retraction and pair separation clauses of TC03. -/

universe s u

namespace TopicsUA.Tame.MinimalRetractionsSpec

open UniversalAlgebra MinimalImagesSpec

def ExistsIdempotentPolynomialType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U : Set A},
    isPrimeIntervalValue α β → isMinimalSetValue α β U →
      ∃ e : A → A, IsUnaryPolynomial M e ∧ Set.range e = U ∧
        (∀ x, e (e x) = e x) ∧ ∀ x ∈ U, e x = x

def ExistsPolynomialSeparatingPairType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U : Set A},
    isPrimeIntervalValue α β → isMinimalSetValue α β U →
      ∀ {a b : A}, β a b → ¬ α a b →
        ∃ p : A → A, IsUnaryPolynomial M p ∧ Set.range p = U ∧ ¬ α (p a) (p b)

end TopicsUA.Tame.MinimalRetractionsSpec
