import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.BlockClosureTrees
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CommonPinLinearBridges

namespace TopicsUA.CSP.ObstructionWhenEveryClosureEmptySpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec (divides isStrong)
open CrucialInstanceSpec
open BlockClosureTreesSpec (Block blockClosure)
open CommonPinLinearBridgesSpec (supportedProjection)

universe u v

/-- The structural alternative of V214 when every dividing block has an empty
coordinate in its greatest arc closure. The second branch uses the identity cover
and retains all occurrences on their used support. -/
def emptyBlockClosures : Prop :=
  ∀ {V : Type v} {D : V → Type u} {n : ℕ}
    [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    (I : TableInstance D) (A : ∀ x, Algebra (signature n) (D x))
    (U : ∀ x, Set (D x)),
    I.CompatibleSpec A →
    crucial I A U → supportedIncidenceIrreducible I → I.CycleConsistentSpec →
    (∀ k : I.Index, (I.table k).scope.Nonempty) →
    (∀ x, isStrong (A x) () (U x)) → I.ArcConsistentCapSpec U →
    (∀ k, rectangular (I.table k)) →
    (∀ (k : I.Index) (i : (I.table k).scope), ∃ θ : Congruence (A i.val),
      isRowCongruence (I.table k) A i θ ∧ Bridges.Spec.IsIrreducible θ) →
    ∀ (z : V) (σ : Congruence (A z)), divides () σ (U z) →
    (∀ b : Block U σ, ¬ ∀ x, (blockClosure I U σ b x).Nonempty) →
    (bridgeConnected I A ∧ linearType I A ∧ I.SubdirectSolutionsSpec) ∨
      (labelledExpandedCover I id I some A A ∧ crucial I A U ∧
        let P := supportedProjection I
        P.AllUsedSpec ∧ P.toInstanceSpec.LinkedSpec ∧
          bridgeConnected P.toInstanceSpec (fun x => A x.val) ∧
          ¬ P.toInstanceSpec.SubdirectSolutionsSpec)

end TopicsUA.CSP.ObstructionWhenEveryClosureEmptySpec
