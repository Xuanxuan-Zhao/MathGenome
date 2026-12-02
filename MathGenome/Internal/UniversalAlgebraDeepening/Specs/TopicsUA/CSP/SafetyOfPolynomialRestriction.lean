import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions

/-! ZF03, solution preservation under a prescribed polynomially complete step. -/

namespace TopicsUA.CSP.SafetyOfPolynomialRestrictionSpec

open UniversalAlgebra CrucialInstanceSpec WalksSpec Strong.StepsSpec


/-- Safety for the incidence test on the variables used by the projected tables. -/
def safetyOfPolynomialRestrictionSupported.{u, v} : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (y : X) (σ : Congruence (domainAlgebras f y))
      (G : Set (D y)),
      specialWNUFamily f →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.CycleConsistentSpec →
      supportedIncidenceIrreducible I.toTableInstance →
      I.toTableInstance.SolvableSpec →
      isStep () (.PC σ) G Set.univ →
      ∃ a ∈ I.toTableInstance.solutionsSpec, a y ∈ G

/-- Safety for the source incidence test on every retained variable. -/
def safetyOfPolynomialRestriction.{u, v} : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (y : X) (σ : Congruence (domainAlgebras f y))
      (G : Set (D y)),
      specialWNUFamily f →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.CycleConsistentSpec →
      incidenceIrreducible I.toTableInstance →
      I.toTableInstance.SolvableSpec →
      isStep () (.PC σ) G Set.univ →
      ∃ a ∈ I.toTableInstance.solutionsSpec, a y ∈ G

end TopicsUA.CSP.SafetyOfPolynomialRestrictionSpec
