import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions

/-! The rectangularity assertion in V211 for a single crucial table. -/

namespace TopicsUA.CSP.RectangularCrucialTableSpec

open UniversalAlgebra
open Strong.StepsSpec (DividingType isWeakStep)
open OperationIdentitiesSpec (signature)
open CrucialInstanceSpec (strongCaps crucial rectangular)

/-- A compatible subdirect table that is crucial at a common multiple dividing
restriction of strong, arc-consistent domains has the parallelogram property
across every cut of its scope. -/
def rectangularOfCrucialSingleton.{u, v} : Prop :=
  ∀ {X : Type v} {D : X → Type u} [∀ x, Finite (D x)] {n : ℕ}
    (Q : Table D) (A : ∀ x, Algebra (signature n) (D x))
    (U V : ∀ x, Set (D x)) (t : DividingType),
    Q.CompatibleSpec A → Q.SubdirectSpec →
    strongCaps A () U → (Q.capSpec U).SubdirectSpec →
    (∀ x, isWeakStep (M := A x) () (.multiple t) (V x) (U x)) →
    crucial (⟨[Q]⟩ : TableInstance D) A V →
    rectangular Q

end TopicsUA.CSP.RectangularCrucialTableSpec
