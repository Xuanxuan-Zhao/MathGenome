import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.Walks

namespace TopicsUA.CSP.PropagateSingleCapSpec

open UniversalAlgebra Strong.StepsSpec
open OperationIdentitiesSpec (signature)

universe u v

/-- A single binary-absorbing, central, or polynomial cap has a nonempty
arc-consistent propagation, with the corresponding type in the stated cases. -/
def propagateSingleCap : Prop :=
  ∀ {n : ℕ} {X : Type v} {D : X → Type u} [Finite X] [∀ x, Finite (D x)]
    (A : ∀ x, Algebra (signature n) (D x)) (I : TableInstance D)
    (U : ∀ x, Set (D x)) (z : X) (B : Set (D z)) (T : StepType (A z)),
    I.CompatibleSpec A → I.CycleConsistentSpec →
    (∀ x, isStrong (A x) () (U x)) → I.ArcConsistentCapSpec U →
    (T = .BA ∨ T = .C ∨ ∃ σ, T = .PC σ) →
    isStep () T B (U z) →
    ∃ L : ∀ x, Set (D x),
      I.ArcConsistentCapSpec L ∧ (∀ x, (L x).Nonempty) ∧
      (∀ x, isStrongIn (A x) () (L x) (U x)) ∧ L z ⊆ B ∧
      (T = .BA →
        (∀ x, isWeakStep (M := A x) () .BA (L x) (U x)) ∧
        ∃ t : Term (signature n) (Fin 2),
          ∀ x (hU : IsSubuniverse (A x) (U x)), L x ≠ U x →
            AbsorptionSpec.absorbsWith hU.algebra (subsetIn (L x) (U x)) t) ∧
      (T = .C → ∀ x, isWeakStep (M := A x) () .C (L x) (U x)) ∧
      ∀ σ, T = .PC σ →
        (∀ x (hU : IsSubuniverse (A x) (U x)), sFree () hU) →
        ∀ x, isWeakStep (M := A x) () (.multiple .PC) (L x) (U x)

end TopicsUA.CSP.PropagateSingleCapSpec
