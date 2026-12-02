import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! Dividing congruences and proper strong steps in the common special WNU signature (SA06). -/

namespace TopicsUA.CSP.Strong.ExistenceOfDividingStepSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)

universe u

/-- A strong subalgebra with a nontrivial quotient free of the two restrictions
has an ambient dividing congruence extending the given congruence. -/
def existsDividingCongruence : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A} {B : Set A}
    (hB : IsSubuniverse M B) (α : Congruence M),
    isStrong M () B →
    Nontrivial (quotientImage α B) →
    CentersSpec.noProperBinaryAbsorber (quotientImageAlgebra α hB) →
    CentersSpec.noProperCenter (quotientImageAlgebra α hB) () →
    ∃ σ : Congruence M, α ≤ σ ∧ divides () σ B

/-- Every nonsingleton strong subalgebra has a proper BA, C, PC or L step. -/
def existsProperStrongStep : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A} {B : Set A},
    isStrong M () B → Nontrivial B →
    ∃ C : Set A, isStep (M := M) () .BA C B ∨ isStep (M := M) () .C C B ∨
      ∃ σ : Congruence M, isStep (M := M) () (.PC σ) C B ∨ isStep (M := M) () (.L σ) C B

end TopicsUA.CSP.Strong.ExistenceOfDividingStepSpec
