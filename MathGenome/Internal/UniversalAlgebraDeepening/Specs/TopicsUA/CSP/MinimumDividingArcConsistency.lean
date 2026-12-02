import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions

/-! The statement of V209 on minimal multiple dividing restrictions. -/

namespace TopicsUA.CSP.MinimumDividingArcConsistencySpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec (DividingType isWeakStep sFree)

universe u v

/-- For a common dividing type, restricting to inclusion-minimal nonempty weak
multiple steps either empties a table or preserves arc consistency. -/
def minimumDividingArcConsistency : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (A : ∀ x, Algebra (signature n) (D x)) (U V : ∀ x, Set (D x)) (t : DividingType),
      I.toTableInstance.CompatibleSpec A →
      I.toTableInstance.ArcConsistentSpec →
      CrucialInstanceSpec.strongCaps A () U →
      I.toTableInstance.ArcConsistentCapSpec U →
      (∀ x (hU : IsSubuniverse (A x) (U x)), sFree () hU) →
      (∀ x, (V x).Nonempty ∧ isWeakStep (M := A x) () (.multiple t) (V x) (U x) ∧
        ∀ W : Set (D x), W.Nonempty → isWeakStep (M := A x) () (.multiple t) W (U x) →
          W ⊆ V x → W = V x) →
      (∃ k : I.toTableInstance.Index, ((I.table k).capSpec V).rows = ∅) ∨
        I.toTableInstance.ArcConsistentCapSpec V

end TopicsUA.CSP.MinimumDividingArcConsistencySpec
