import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LinkedDeficiencyFieldEnlargement

/-! ZF05, one equation for the lifting set of a minimally deficient linked instance. -/

namespace TopicsUA.CSP.OneEquationForLinkedDeficiencySpec

open UniversalAlgebra Affine Affine.BasicSpec CrucialInstanceSpec WalksSpec
open LinkedDeficiencyFieldEnlargementSpec (allWeakened)

private def conclusionWith.{u, v}
    (irreducible : ∀ {X : Type v} {D : X → Type u}, TableInstance D → Prop) : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (F : ParameterFamily (domainAlgebras f)),
      specialWNUFamily f →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.LinkedSpec →
      I.toTableInstance.CycleConsistentSpec →
      irreducible I.toTableInstance →
      (∀ x (h : UniversalAlgebra.IsSubuniverse (domainAlgebras f x) (Set.univ : Set (D x))),
        Strong.StepsSpec.sFree () h) →
      (∀ (k : I.toTableInstance.Index) (i : (I.table k).scope), ¬ (I.table k).DummySpec i) →
      (∀ x, (F.quotients x).congruence = LeastLinearQuotientSpec.leastLinearCongruence (f x)) →
      (allWeakened I.toTableInstance f).SubdirectSolutionsSpec →
      (∀ k : I.toTableInstance.Index,
        liftingSet F (I.toTableInstance.replaceByWeakeningsSpec (domainAlgebras f) k) = Set.univ) →
      let E := liftingSet F I.toTableInstance
      E = Set.univ ∨ E = ∅ ∨ isAffineOfCodimension E 1

/-- The supported version used by the algorithm. Linkedness is still required
on all original variables. -/
def oneEquationForLinkedDeficiencySupported.{u, v} : Prop :=
  conclusionWith.{u, v} (@supportedIncidenceIrreducible.{u, v})

/-- The source version, testing irreducibility on all retained variables. -/
def oneEquationForLinkedDeficiency.{u, v} : Prop :=
  conclusionWith.{u, v} (@incidenceIrreducible.{u, v})

private def conclusionForPrimeSpaceWith.{u, v}
    (irreducible : ∀ {X : Type v} {D : X → Type u}, TableInstance D → Prop) : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (P : PrimeSpace),
      let A := domainAlgebras f
      let θ := fun x => LeastLinearQuotientSpec.leastLinearCongruence (f x)
      ∀ (φ : Hom (OperationIdentitiesSpec.algebra (sumInputs P (m := n)))
          (Algebra.pi fun x => (θ x).quotientAlgebra)),
        let lifts := fun (J : TableInstance D) =>
          {b : P.Point | ∃ a ∈ J.solutionsSpec, ∀ x, (θ x).quotientMap (a x) = φ b x}
        specialWNUFamily f →
        (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ (n - 1)) →
        I.toTableInstance.CompatibleSpec A →
        I.toTableInstance.LinkedSpec →
        I.toTableInstance.CycleConsistentSpec →
        irreducible I.toTableInstance →
        (∀ x (h : IsSubuniverse (A x) (Set.univ : Set (D x))),
          Strong.StepsSpec.sFree () h) →
        (∀ (k : I.toTableInstance.Index) (i : (I.table k).scope), ¬ (I.table k).DummySpec i) →
        (allWeakened I.toTableInstance f).SubdirectSolutionsSpec →
        (∀ k : I.toTableInstance.Index,
          lifts (I.toTableInstance.replaceByWeakeningsSpec A k) = Set.univ) →
        let E := lifts I.toTableInstance
        E = Set.univ ∨ E = ∅ ∨ isAffineOfCodimension E 1

/-- The supported result for the actual least linear quotients at every special
WNU arity. Zero-dimensional blocks contribute no prime-field factors. -/
def oneEquationForLinkedDeficiencySupportedForPrimeSpace.{u, v} : Prop :=
  conclusionForPrimeSpaceWith.{u, v} (@supportedIncidenceIrreducible.{u, v})

/-- ZF05 with the actual least linear quotient maps, including the empty prime
product at arity two and the irreducibility test on all retained variables. -/
def oneEquationForLinkedDeficiencyForPrimeSpace.{u, v} : Prop :=
  conclusionForPrimeSpaceWith.{u, v} (@incidenceIrreducible.{u, v})

end TopicsUA.CSP.OneEquationForLinkedDeficiencySpec
