import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent specification of SA10. -/

namespace TopicsUA.CSP.Restrictions.LinkedFullNeighborsSpec

open UniversalAlgebra

universe s u v

/-- In a compatible linked subdirect relation, the full columns form a nonempty
binary absorber and center if the left factor has neither proper nonempty type. -/
def linkedFullColumns : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    {M : Algebra S A} {N : Algebra S B} {w : S.Symbol} {R : Set (A × B)},
      (∀ σ a, M.op σ (fun _ => a) = a) →
      (∀ σ b, N.op σ (fun _ => b) = b) →
      OperationIdentitiesSpec.specialWNU (M.op w) →
      OperationIdentitiesSpec.specialWNU (N.op w) →
      CentersSpec.noProperBinaryAbsorber M →
      CentersSpec.noProperCenter M w →
      AbsorptionSpec.compatible M N R →
      AbsorptionSpec.subdirect R →
      AbsorptionSpec.linked R →
      let U : Set B := {b | ∀ a : A, (a, b) ∈ R}
      U.Nonempty ∧ CentersSpec.binaryAbsorber N U ∧ CentersSpec.center N w U

end TopicsUA.CSP.Restrictions.LinkedFullNeighborsSpec
