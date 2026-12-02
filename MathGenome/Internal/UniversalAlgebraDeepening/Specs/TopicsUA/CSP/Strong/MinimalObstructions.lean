import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.SurjectivePreimages

/-! Independent specifications for SA07. A finite family is indexed by `Fin k`. -/

namespace TopicsUA.CSP.Strong.MinimalObstructionsSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)

universe u

/-- An individual restriction with its dividing type recorded. -/
def individual {n : ℕ} {A : Type u} {M : Algebra (signature n) A} :
    StepType M → Prop
  | .BA | .C | .S | .L _ | .PC _ => True
  | .D _ | .multiple _ => False

/-- Minimal incompatible families in one ambient algebra, with their
ambient bridge or congruence data. -/
def minimalStrongObstruction : Prop :=
  ∀ {k n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {B C : Fin k → Set A} {T : Fin k → StepType M},
    (∀ i, individual (T i)) →
    (∀ i, isStrong M () (B i)) →
    (∀ i, isStep () (T i) (C i) (B i)) →
    (¬ ∃ a, ∀ i, a ∈ C i) →
    (∀ i, ∃ a ∈ B i, ∀ j, j ≠ i → a ∈ C j) →
    (∀ i, T i = .BA) ∨
    (∃ σ : Fin k → Congruence M, (∀ i, T i = .L (σ i)) ∧
      ∀ i j, ∃ U : Set ((A × A) × (A × A)),
        Bridges.Spec.IsBridge (σ i) (σ j) U ∧
          Bridges.Spec.diagonal U = {p | Relation.Comp (σ i) (σ j) p.1 p.2}) ∨
    (k = 2 ∧ ∀ i, T i = .C) ∨
    (k = 2 ∧ ∃ σ : Congruence M, ∀ i, T i = .PC σ)

/-- The coordinatewise obstruction inside a compatible subdirect relation.
The isomorphism in the polynomial case has graph exactly the quotient image
of the two-coordinate projection. -/
def minimalSubdirectObstruction : Prop :=
  ∀ {k n : ℕ} {A : Fin k → Type u} [∀ i, Finite (A i)]
    {M : ∀ i, Algebra (signature n) (A i)} {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Algebra.pi M) R)
    {B C : ∀ i, Set (A i)} {T : ∀ i, StepType (M i)},
    (∀ i, Function.Surjective (SurjectivePreimagesSpec.relationProjection hR i)) →
    (∀ i, individual (T i)) →
    (∀ i, isStrong (M i) () (B i)) →
    (∀ i, isStep () (T i) (C i) (B i)) →
    (¬ ∃ r ∈ R, ∀ i, r i ∈ C i) →
    (∀ i, ∃ r ∈ R, r i ∈ B i ∧ ∀ j, j ≠ i → r j ∈ C j) →
    (∀ i, T i = .BA) ∨
    (∃ σ : ∀ i, Congruence (M i), (∀ i, T i = .L (σ i)) ∧
      ∀ i j, ∃ U : Set ((A i × A i) × (A j × A j)),
        Bridges.Spec.IsBridge (σ i) (σ j) U ∧
          Bridges.Spec.diagonal U = {p | ∃ r ∈ R, σ i p.1 (r i) ∧ σ j (r j) p.2}) ∨
    (k = 2 ∧ ∀ i, T i = .C) ∨
    (k = 2 ∧ ∃ σ : ∀ i, Congruence (M i), (∀ i, T i = .PC (σ i)) ∧
      ∀ i j, i ≠ j →
        ∃ e : AlgIso (σ i).quotientAlgebra (σ j).quotientAlgebra,
          ∀ a b, e a = b ↔
            ∃ r ∈ R, (σ i).quotientMap (r i) = a ∧ (σ j).quotientMap (r j) = b)

end TopicsUA.CSP.Strong.MinimalObstructionsSpec
