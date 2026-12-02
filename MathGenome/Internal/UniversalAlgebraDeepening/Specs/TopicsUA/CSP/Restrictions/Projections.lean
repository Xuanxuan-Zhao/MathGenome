import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent specifications for BR02. -/

namespace TopicsUA.CSP.Restrictions.ProjectionsSpec

open UniversalAlgebra

universe u v

/-- Restricting coordinates in `K` by a common binary absorbing term gives a
nonempty subalgebra in the chosen coordinate, absorbed by that same term. -/
def projectionAbsorbsWith : Prop :=
  ∀ {I : Type v} [Finite I] {A : I → Type u} {n : Nat}
    (w : ∀ i, (Fin n → A i) → A i)
    (R : Set (∀ i, A i)) (K : Set I) (U : ∀ i, Set (A i)) (j : I)
    (t : Term (OperationIdentitiesSpec.signature n) (Fin 2)),
    (∀ i, Tame.TaylorIdentitySpec.idempotentOperation (w i)) →
    IsSubuniverse (Algebra.pi (fun i => OperationIdentitiesSpec.algebra (w i))) R →
    (∀ a : A j, ∃ r ∈ R, r j = a) →
    (R ∩ K.pi U).Nonempty →
    (∀ i ∈ K, IsSubuniverse (OperationIdentitiesSpec.algebra (w i)) (U i)) →
    (∀ i ∈ K, AbsorptionSpec.absorbsWith (OperationIdentitiesSpec.algebra (w i)) (U i) t) →
    let P := (fun r : ∀ i, A i => r j) '' (R ∩ K.pi U)
    IsSubuniverse (OperationIdentitiesSpec.algebra (w j)) P ∧ P.Nonempty ∧
      AbsorptionSpec.absorbsWith (OperationIdentitiesSpec.algebra (w j)) P t

/-- Restricting coordinates in `K` to centers gives a center in the chosen
coordinate. Every factor has a special WNU operation, including outside `K`. -/
def projectionIsCenter : Prop :=
  ∀ {I : Type v} [Finite I] {A : I → Type u} [∀ i, Finite (A i)] {n : Nat}
    (w : ∀ i, (Fin n → A i) → A i)
    (R : Set (∀ i, A i)) (K : Set I) (U : ∀ i, Set (A i)) (j : I),
    (∀ i, OperationIdentitiesSpec.specialWNU (w i)) →
    IsSubuniverse (Algebra.pi (fun i => OperationIdentitiesSpec.algebra (w i))) R →
    (∀ a : A j, ∃ r ∈ R, r j = a) →
    (R ∩ K.pi U).Nonempty →
    (∀ i ∈ K, CentersSpec.oneOperationCenter (w i) (U i)) →
    CentersSpec.oneOperationCenter (w j) ((fun r : ∀ i, A i => r j) '' (R ∩ K.pi U))

end TopicsUA.CSP.Restrictions.ProjectionsSpec
