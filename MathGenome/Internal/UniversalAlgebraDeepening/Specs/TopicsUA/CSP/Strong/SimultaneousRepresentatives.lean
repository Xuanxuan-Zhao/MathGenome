import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! Independent specification of SA12. -/

namespace TopicsUA.CSP.Strong.SimultaneousRepresentativesSpec

open UniversalAlgebra

universe s u

/-- Any finite tuple in the quotient image has ambient representatives in one
class of the second congruence. -/
def simultaneousRepresentatives : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Finite A]
    {w : S.Symbol} {σ α : Congruence M} {B : Set A},
    StepsSpec.divides w σ B → ¬ α ≤ σ →
    ∀ {n : ℕ} (q : Fin n → StepsSpec.quotientImage σ B),
      ∃ c : A, ∃ a : Fin n → A,
        ∀ i, σ.quotientMap (a i) = (q i).val ∧ α c (a i)

end TopicsUA.CSP.Strong.SimultaneousRepresentativesSpec
