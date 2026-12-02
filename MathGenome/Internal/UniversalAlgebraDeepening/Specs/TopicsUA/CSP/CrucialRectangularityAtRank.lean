import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions

/-! The rectangularity step in the rank induction of V214. -/

namespace TopicsUA.CSP.CrucialRectangularityAtRankSpec

open UniversalAlgebra
open CrucialInstanceSpec
open Strong.StepsSpec (dividingStep)
open WalksSpec (domainAlgebras)

section

universe u v

/-- The rank counts all current cap elements, including those at unused variables. -/
noncomputable def capRank {X : Type v} {D : X → Type u} [Finite X]
    (U : ∀ x, Set (D x)) : ℕ :=
  letI := Fintype.ofFinite X
  ∑ x, Nat.card (U x)

/-- A subinstance on its used support consists of whole table occurrences of the
cover, reindexed on the retained variables. -/
def linkedBridgeSubinstance {X : Type v} {D : X → Type u} {n : ℕ}
    (J : TableInstance D) (f : DomainOperations D n) : Prop :=
  ∃ P : J.ProjectionInstance,
    P.AllUsedSpec ∧
    (∀ c ∈ P.occurrences, ∀ x ∈ (J.table c.parent).scope,
      ∃ i : c.scope, i.val.val = x) ∧
    P.toInstanceSpec.LinkedSpec ∧
    bridgeConnected P.toInstanceSpec (domainAlgebras fun x => f x.val) ∧
    ¬ P.toInstanceSpec.SubdirectSolutionsSpec

/-- The two structural outcomes of V214(1), together with its rectangularity
conclusion. -/
def structuralConclusion {X : Type v} {D : X → Type u} [∀ x, Finite (D x)] {n : ℕ}
    (I : TableInstance D) (f : DomainOperations D n) (U : ∀ x, Set (D x)) : Prop :=
  (∀ k, rectangular (I.table k)) ∧
    ((bridgeConnected I (domainAlgebras f) ∧ linearType I (domainAlgebras f) ∧
        I.SubdirectSolutionsSpec) ∨
      ∃ (Y : Type v) (parent : Y → X) (J : AmbientTableInstance (fun y => D (parent y)))
        (oldLabel : Y → Option X),
        labelledExpandedCover I parent J.toTableInstance oldLabel
          (domainAlgebras f) (domainAlgebras fun y => f (parent y)) ∧
        J.toTableInstance.CompatibleSpec (domainAlgebras fun y => f (parent y)) ∧
        (letI := J.finiteDomain
         crucial J.toTableInstance (domainAlgebras fun y => f (parent y)) fun y => U (parent y)) ∧
        linkedBridgeSubinstance J.toTableInstance fun y => f (parent y))

end

/-- The supported form of V214(1), available at all strictly smaller ranks. -/
def structuralBelow.{u, v} (rank : ℕ) : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteVariables
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (U : ∀ x, Set (D x)),
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.CycleConsistentSpec →
      supportedIncidenceIrreducible I.toTableInstance →
      (∀ k : I.toTableInstance.Index, (I.table k).scope.Nonempty) →
      strongCaps (domainAlgebras f) () U →
      I.toTableInstance.ArcConsistentCapSpec U →
      crucial I.toTableInstance (domainAlgebras f) U →
      capRank U < rank →
      structuralConclusion I.toTableInstance f U

/-- At the dividing-descent stage of V214, each table is rectangular and its
row congruences are proper irreducible congruences of the ambient algebras. -/
def crucialRectangularityAtRank.{u, v} : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteVariables
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (U : ∀ x, Set (D x)),
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.CycleConsistentSpec →
      supportedIncidenceIrreducible I.toTableInstance →
      (∀ k : I.toTableInstance.Index, (I.table k).scope.Nonempty) →
      strongCaps (domainAlgebras f) () U →
      I.toTableInstance.ArcConsistentCapSpec U →
      crucial I.toTableInstance (domainAlgebras f) U →
      (∀ x (hU : IsSubuniverse (domainAlgebras f x) (U x)),
        CentersSpec.noProperBinaryAbsorber hU.algebra ∧ CentersSpec.noProperCenter hU.algebra ()) →
      (∃ (z : X) (σ : Congruence (domainAlgebras f z)) (B : Set (D z)),
        dividingStep () .D σ B (U z)) →
      structuralBelow.{u, v} (capRank U) →
      ∀ k : I.toTableInstance.Index, rectangular (I.table k) ∧
        ∀ i : (I.table k).scope, ∃ θ : Congruence (domainAlgebras f i.val),
          isRowCongruence (I.table k) (domainAlgebras f) i θ ∧ Bridges.Spec.IsIrreducible θ

end TopicsUA.CSP.CrucialRectangularityAtRankSpec
