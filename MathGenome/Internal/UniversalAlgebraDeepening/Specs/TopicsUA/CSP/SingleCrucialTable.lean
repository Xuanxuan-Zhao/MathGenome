import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions

/-! V211, the structure of a single obstructing table. -/

namespace TopicsUA.CSP.SingleCrucialTableSpec

open UniversalAlgebra
open Strong.StepsSpec (DividingType isWeakStep dividingType leastExtension)
open OperationIdentitiesSpec (signature)
open CrucialInstanceSpec (strongCaps crucial rectangular isRowCongruence)

def singleCrucialTable.{u, v} : Prop :=
  ∀ {X : Type v} {D : X → Type u} [∀ x, Finite (D x)] {n : ℕ}
    (Q : Table D) (A : ∀ x, Algebra (signature n) (D x))
    (U V : ∀ x, Set (D x)) (t : DividingType),
    Q.CompatibleSpec A → Q.SubdirectSpec →
    strongCaps A () U → (Q.capSpec U).SubdirectSpec →
    (∀ x, isWeakStep (M := A x) () (.multiple t) (V x) (U x)) →
    crucial (⟨[Q]⟩ : TableInstance D) A V →
    rectangular Q ∧
      (∀ i : Q.scope, ∃ θ : Congruence (A i.val),
        isRowCongruence Q A i θ ∧ dividingType t θ ∧ U i.val ×ˢ U i.val ⊆ leastExtension θ) ∧
      (t = .PC → Q.scope.Nonempty → Q.scope.card = 2) ∧
      (Q.scope = ∅ → Q.rows = ∅)

end TopicsUA.CSP.SingleCrucialTableSpec
