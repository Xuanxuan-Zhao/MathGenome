import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CommonPinLinearBridges
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.DeficientBlockWeakenings

namespace TopicsUA.CSP.LinearBlockFamilyTransportSpec

open UniversalAlgebra
open BlockClosureTreesSpec DeficientBlockWeakeningsSpec
open CrucialInstanceSpec Strong.StepsSpec WalksSpec

universe u v

/-- The two structural outcomes of V214 in the linear-family branch, where the
second outcome can use the identity cover and its projection to the used variables. -/
def structuralAlternative {V : Type v} {D : V → Type u} {n : ℕ}
    [∀ x, Finite (D x)] (I : TableInstance D)
    (A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x))
    (U : ∀ x, Set (D x)) : Prop :=
  (bridgeConnected I A ∧ linearType I A ∧ I.SubdirectSolutionsSpec) ∨
    (labelledExpandedCover I id I some A A ∧ crucial I A U ∧
      let P := CommonPinLinearBridgesSpec.supportedProjection I
      P.AllUsedSpec ∧ P.toInstanceSpec.LinkedSpec ∧
        bridgeConnected P.toInstanceSpec (fun x => A x.val) ∧
        ¬ P.toInstanceSpec.SubdirectSolutionsSpec)

/-- V214 for a deficient family whose members are bridge-connected linear
instances with subdirect ambient solutions. Trees are actual parent-table
covers and have their full, capped and block-root properties. -/
def linearBlockFamilyTransport : Prop :=
  ∀ {V : Type v} {D : V → Type u} {n : ℕ}
    [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    (f : DomainOperations D n) (I : TableInstance D)
    (U : ∀ x, Set (D x)) (z : V) (σ : Congruence (domainAlgebras f z))
    (t : DividingType) (C : Set (D z)),
    let A := domainAlgebras f
    specialWNUFamily f →
    I.CompatibleSpec A → I.CycleConsistentSpec →
    (∀ k : I.Index, (I.table k).scope.Nonempty) →
    I.UsedSpec z → incidenceConnected I →
    supportedIncidenceIrreducible I → crucial I A U →
    strongCaps A () U → I.ArcConsistentCapSpec U →
    (t = .PC ∨ t = .L) → dividingStep () t σ C (U z) →
    (∀ k : I.Index, rectangular (I.table k) ∧
      ∀ i : (I.table k).scope, ∃ θ, isRowCongruence (I.table k) A i θ ∧
        Bridges.Spec.IsIrreducible θ) →
    Nonempty (LiveBlock I U σ) →
    (∀ b : LiveBlock I U σ,
      strongCaps A () (blockClosure I U σ b.val) ∧
      I.ArcConsistentCapSpec (blockClosure I U σ b.val) ∧
      totalSize (blockClosure I U σ b.val) < totalSize U) →
    ∀ (L : ∀ x, RootedTree D x), witnesses I U σ L →
    ∀ (K₀ : NormalizedInstance A), K₀.toInstance.constraints.Perm I.constraints →
    ∀ (F : Set (NormalizedInstance A)), IsDeficientFamily I U σ K₀ F →
    (∀ K ∈ F, bridgeConnected K.toInstance A ∧ linearType K.toInstance A ∧
      K.toInstance.SubdirectSolutionsSpec) →
    structuralAlternative I A U

end TopicsUA.CSP.LinearBlockFamilyTransportSpec
