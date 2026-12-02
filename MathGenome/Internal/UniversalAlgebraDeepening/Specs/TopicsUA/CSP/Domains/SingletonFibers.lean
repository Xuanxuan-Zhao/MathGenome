import Mathlib.Algebra.Group.Defs
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent statement of DU03. -/

namespace TopicsUA.CSP.SingletonFibersSpec

open UniversalAlgebra

universe u

/-- A proper compatible relation with full proper projections and unique completions
forces a proper subdirect binary relation with a full row, or a compatible equal-sums
relation for an abelian group on the original carrier. -/
def singletonFibersAlternatives : Prop :=
  ∀ {A : Type u} [Finite A] {m n : Nat} (w : (Fin m → A) → A)
      (R : Set (Fin n → A)),
    3 ≤ m → (∀ a : A, w (fun _ => a) = a) → 3 ≤ n →
    IsSubuniverse (Algebra.pi fun _ : Fin n => OperationIdentitiesSpec.algebra w) R →
    R ≠ Set.univ →
    (∀ I : Set (Fin n), I ≠ Set.univ → ∀ t : Fin n → A,
      ∃ s ∈ R, ∀ i ∈ I, s i = t i) →
    (∀ (i : Fin n) (t : Fin n → A), ∃! s, s ∈ R ∧ ∀ j ≠ i, s j = t j) →
    (∃ Q : Set (A × A), Q ≠ Set.univ ∧
      AbsorptionSpec.compatible (OperationIdentitiesSpec.algebra w)
        (OperationIdentitiesSpec.algebra w) Q ∧
      AbsorptionSpec.subdirect Q ∧ (CentersSpec.fullRows Q).Nonempty) ∨
    ∃ G : AddCommGroup A,
      letI := G
      IsSubuniverse (Algebra.pi fun _ : Fin 4 => OperationIdentitiesSpec.algebra w)
        {t | t 0 + t 1 = t 2 + t 3}

end TopicsUA.CSP.SingletonFibersSpec
