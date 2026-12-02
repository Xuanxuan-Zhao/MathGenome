import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ArcPruningTrees
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

namespace TopicsUA.CSP.StrongArcPruningSpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec (isStrongIn isStrong)


/-- Nonempty simultaneous arc pruning gives a strong descent from each cap in its
original ambient domain. -/
def strongArcPruning.{u, v} : Prop :=
  ∀ {n : ℕ} {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)]
    (A : ∀ x, Algebra (signature n) (D x)) (I : TableInstance D)
    (U : ∀ x, Set (D x)),
    I.CompatibleSpec A → I.ArcConsistentSpec →
    (∀ x, isStrong (A x) () (U x)) →
    (∀ x, (ArcPruningTreesSpec.arcClosure I U x).Nonempty) →
    ∀ x, isStrongIn (A x) () (ArcPruningTreesSpec.arcClosure I U x) (U x) ∧
      isStrong (A x) () (U x)

end TopicsUA.CSP.StrongArcPruningSpec
