import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialStructureAndPreservation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.PrimeWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LeastLinearQuotient

/-! The field enlargement in the arc-consistent case of ZF05. -/

namespace TopicsUA.CSP.LinkedDeficiencyFieldEnlargementSpec

open UniversalAlgebra
open Affine Affine.BasicSpec CrucialInstanceSpec WalksSpec
open scoped BigOperators

/-- The conjunction of the full simultaneous weakening lists of the original occurrences. -/
noncomputable def allWeakened.{u, v} {X : Type v} {D : X → Type u} {n : ℕ}
    [∀ x, Finite (D x)] (I : TableInstance D) (f : DomainOperations D n) :
    TableInstance D :=
  ⟨I.constraints.flatMap fun T => T.weakeningTablesSpec (domainAlgebras f)⟩

/-- At a failed parameter with arc-consistent fibers, one original occurrence
admits a strict compatible enlargement with one new prime-field coordinate. -/
def linkedDeficiencyFieldEnlargement.{u, v} : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (F : ParameterFamily (domainAlgebras f)) (b : F.space.Point),
      specialWNUFamily f →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.LinkedSpec →
      I.toTableInstance.CycleConsistentSpec →
      supportedIncidenceIrreducible I.toTableInstance →
      (∀ x (h : IsSubuniverse (domainAlgebras f x) (Set.univ : Set (D x))),
        Strong.StepsSpec.sFree () h) →
      (∀ k : I.toTableInstance.Index, (I.table k).scope.Nonempty) →
      (∀ (k : I.toTableInstance.Index) (i : (I.table k).scope), ¬ (I.table k).DummySpec i) →
      (∀ x, (F.quotients x).congruence = LeastLinearQuotientSpec.leastLinearCongruence (f x)) →
      (allWeakened I.toTableInstance f).SubdirectSolutionsSpec →
      minimallyDeficient F I.toTableInstance →
      b ∉ liftingSet F I.toTableInstance →
      I.toTableInstance.ArcConsistentCapSpec
        (fun x => {a | quotientMap (F.quotients x) a = F.parametrization b x}) →
      ∃ (k : I.toTableInstance.Index) (p : ℕ), p.Prime ∧ p ∣ (n - 1) ∧
        let T := I.table k
        let A := domainAlgebras f
        let K := OperationIdentitiesSpec.algebra (fun z : Fin n → ZMod p => ∑ j, z j)
        ∃ R : Set (ScopeTuple D T.scope × ZMod p),
          AbsorptionSpec.compatible (Algebra.pi (fun i : T.scope => A i.val)) K R ∧
          T.StrictWeakeningSpec A (Bridges.Spec.leftProjection R) ∧
          ∀ r, (r, 0) ∈ R ↔ r ∈ T.rows

/-- The same enlargement for a homomorphism into the actual least linear
quotients. Only nonempty prime blocks impose a divisibility condition, so
the one-element parameter product is permitted also at arity two. -/
def linkedDeficiencyFieldEnlargementForPrimeSpace.{u, v} : Prop :=
  ∀ {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (P : PrimeSpace),
      let A := domainAlgebras f
      let θ := fun x => LeastLinearQuotientSpec.leastLinearCongruence (f x)
      ∀ (φ : Hom (OperationIdentitiesSpec.algebra (sumInputs P (m := n)))
          (Algebra.pi fun x => (θ x).quotientAlgebra)) (b : P.Point),
        let fiber := fun (a : P.Point) (x : X) => {d : D x | (θ x).quotientMap d = φ a x}
        specialWNUFamily f →
        (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ (n - 1)) →
        I.toTableInstance.CompatibleSpec A →
        I.toTableInstance.LinkedSpec →
        I.toTableInstance.CycleConsistentSpec →
        supportedIncidenceIrreducible I.toTableInstance →
        (∀ x (h : IsSubuniverse (A x) (Set.univ : Set (D x))),
          Strong.StepsSpec.sFree () h) →
        (∀ k : I.toTableInstance.Index, (I.table k).scope.Nonempty) →
        (∀ (k : I.toTableInstance.Index) (i : (I.table k).scope), ¬ (I.table k).DummySpec i) →
        (allWeakened I.toTableInstance f).SubdirectSolutionsSpec →
        (∀ (k : I.toTableInstance.Index) (a : P.Point),
          ((I.toTableInstance.replaceByWeakeningsSpec A k).capSpec (fiber a)).SolvableSpec) →
        ¬ (I.toTableInstance.capSpec (fiber b)).SolvableSpec →
        I.toTableInstance.ArcConsistentCapSpec (fiber b) →
        ∃ (k : I.toTableInstance.Index) (p : ℕ), p.Prime ∧ p ∣ (n - 1) ∧
          let T := I.table k
          let K := OperationIdentitiesSpec.algebra (fun z : Fin n → ZMod p => ∑ j, z j)
          ∃ R : Set (ScopeTuple D T.scope × ZMod p),
            AbsorptionSpec.compatible (Algebra.pi (fun i : T.scope => A i.val)) K R ∧
            T.StrictWeakeningSpec A (Bridges.Spec.leftProjection R) ∧
            ∀ r, (r, 0) ∈ R ↔ r ∈ T.rows

end TopicsUA.CSP.LinkedDeficiencyFieldEnlargementSpec
