import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subuniverses
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

/-! Specification for CS07, the cyclic relation criterion. -/

namespace TopicsUA.CSP.CyclicRelationCriterionSpec

open UniversalAlgebra

universe s u

/-- An idempotent finite algebra has an `n`-ary cyclic term operation exactly
when each nonempty, cyclically shift-closed subalgebra of its `n`-th power
contains a constant tuple. -/
def cyclicTermIffConstantInCyclicSubalgebras : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
    (M : Algebra S A) (n : Nat)
    (_ : ∀ (σ : S.Symbol) (a : A), M.op σ (fun _ => a) = a) (_ : 2 ≤ n),
    (∃ t : Term S (Fin n), OperationIdentitiesSpec.cyclic (fun a => t.eval M a)) ↔
      ∀ R : Set (Fin n → A), IsSubuniverse (Algebra.pi (fun _ : Fin n => M)) R →
        R.Nonempty →
        (∀ a ∈ R, (fun i => a (finRotate n i)) ∈ R) →
        ∃ c : A, (fun _ : Fin n => c) ∈ R

end TopicsUA.CSP.CyclicRelationCriterionSpec
