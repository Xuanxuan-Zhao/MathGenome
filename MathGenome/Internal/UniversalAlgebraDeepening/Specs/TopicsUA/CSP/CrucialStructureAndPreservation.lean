import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialRectangularityAtRank

/-! V214, the structure of crucial restrictions and preservation under uniform absorption. -/

namespace TopicsUA.CSP.CrucialStructureAndPreservationSpec

open UniversalAlgebra
open CrucialInstanceSpec CrucialRectangularityAtRankSpec
open Strong.StepsSpec WalksSpec

universe u v

/-- A single uniform weak step, with the same choice of binary absorption or
center at every coordinate. -/
def UniformAbsorption {X : Type v} {D : X → Type u} {n : ℕ}
    [∀ x, Finite (D x)] (f : DomainOperations D n) (U V : ∀ x, Set (D x)) : Prop :=
  (∀ x, isWeakStep (M := domainAlgebras f x) () .BA (V x) (U x)) ∨
  (∀ x, isWeakStep (M := domainAlgebras f x) () .C (V x) (U x))

/-- The joint statement with supported incidence irreducibility, used in the
induction when tables are replaced by their strict weakenings. -/
def crucialStructureAndPreservationSupported : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (U : ∀ x, Set (D x)),
      specialWNUFamily f →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.CycleConsistentSpec →
      supportedIncidenceIrreducible I.toTableInstance →
      (∀ k : I.toTableInstance.Index, (I.table k).scope.Nonempty) →
      strongCaps (domainAlgebras f) () U →
      I.toTableInstance.ArcConsistentCapSpec U →
      (crucial I.toTableInstance (domainAlgebras f) U →
        structuralConclusion I.toTableInstance f U) ∧
      ((I.toTableInstance.capSpec U).SolvableSpec →
        ∀ V : ∀ x, Set (D x), UniformAbsorption f U V →
          I.toTableInstance.ArcConsistentCapSpec V →
          (I.toTableInstance.capSpec V).SolvableSpec)

/-- The original V214 hypothesis tests every variable retained in a
projection, with its original ambient domain. -/
def crucialStructureAndPreservation : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (U : ∀ x, Set (D x)),
      specialWNUFamily f →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.CycleConsistentSpec →
      incidenceIrreducible I.toTableInstance →
      (∀ k : I.toTableInstance.Index, (I.table k).scope.Nonempty) →
      strongCaps (domainAlgebras f) () U →
      I.toTableInstance.ArcConsistentCapSpec U →
      (crucial I.toTableInstance (domainAlgebras f) U →
        structuralConclusion I.toTableInstance f U) ∧
      ((I.toTableInstance.capSpec U).SolvableSpec →
        ∀ V : ∀ x, Set (D x), UniformAbsorption f U V →
          I.toTableInstance.ArcConsistentCapSpec V →
          (I.toTableInstance.capSpec V).SolvableSpec)

end TopicsUA.CSP.CrucialStructureAndPreservationSpec
