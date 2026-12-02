import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions

/-! ZF04, solvability under a prescribed single-variable nonlinear restriction. -/

namespace TopicsUA.CSP.SafetyOfNonlinearRestrictionsSpec

open UniversalAlgebra CrucialInstanceSpec WalksSpec Strong.StepsSpec

/-- Each proper nonlinear choice preserves solvability under supported incidence irreducibility. -/
def safetyOfNonlinearRestrictionsSupported.{u, v} : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (y : X) (G : Set (D y)),
      specialWNUFamily f →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.CycleConsistentSpec →
      supportedIncidenceIrreducible I.toTableInstance →
      (isStep (M := domainAlgebras f y) () .BA G Set.univ ∨
        isStep (M := domainAlgebras f y) () .C G Set.univ ∨
        ∃ σ : Congruence (domainAlgebras f y), isStep () (.PC σ) G Set.univ) →
      (I.toTableInstance.SolvableSpec ↔ ∃ a ∈ I.toTableInstance.solutionsSpec, a y ∈ G)

/-- The source statement tests incidence irreducibility on every retained variable. -/
def safetyOfNonlinearRestrictions.{u, v} : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (y : X) (G : Set (D y)),
      specialWNUFamily f →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.CycleConsistentSpec →
      incidenceIrreducible I.toTableInstance →
      (isStep (M := domainAlgebras f y) () .BA G Set.univ ∨
        isStep (M := domainAlgebras f y) () .C G Set.univ ∨
        ∃ σ : Congruence (domainAlgebras f y), isStep () (.PC σ) G Set.univ) →
      (I.toTableInstance.SolvableSpec ↔ ∃ a ∈ I.toTableInstance.solutionsSpec, a y ∈ G)

end TopicsUA.CSP.SafetyOfNonlinearRestrictionsSpec
