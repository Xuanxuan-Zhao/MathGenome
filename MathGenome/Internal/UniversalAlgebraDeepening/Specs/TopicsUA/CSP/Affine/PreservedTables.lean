import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.Basic
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Kernels

/-! Independent specifications for affine relation tables and their closure properties. -/

namespace TopicsUA.CSP.Affine

open UniversalAlgebra

universe u v w

/-- A presentation of a product obtained by grouping its original scalar coordinates
by prime. The algebra isomorphism realizes this coordinate correspondence. -/
structure ProductPresentation {m : ℕ} {I : Type u} (P : I → PrimeLinearSpace m) where
  space : PrimeLinearSpace m
  coordinates : space.Coordinate ≃ (Σ i : I, (P i).Coordinate)
  prime_eq (c : space.Coordinate) : (coordinates c).2.1.val = c.1.val
  coordinateIso : AlgIso (Algebra.pi fun i => (P i).algebraSpec) space.algebraSpec
  apply_coordinate (x : ∀ i, (P i).Point) (c : space.Coordinate) :
    coordinateIso x c.1 c.2 =
      ZMod.ringEquivCongr (prime_eq c) (x (coordinates c).1 (coordinates c).2.1 (coordinates c).2.2)

namespace PreservedTablesSpec

def productPresentation : Prop :=
  ∀ {m : ℕ} {I : Type u} [Fintype I] (P : I → PrimeLinearSpace m),
    3 ≤ m → Nonempty (ProductPresentation P)

def preservedIsAffine : Prop :=
  ∀ {m : ℕ} (P : PrimeLinearSpace m) (R : Set P.Point),
    IsSubuniverse P.algebraSpec R → R.Nonempty → BasicSpec.isAffine R

def preservedProductIsAffine : Prop :=
  ∀ {m : ℕ} {I : Type u} (P : I → PrimeLinearSpace m) (Q : ProductPresentation P)
    (R : Set (∀ i, (P i).Point)),
    IsSubuniverse (Algebra.pi fun i => (P i).algebraSpec) R → R.Nonempty →
      BasicSpec.isAffine (Q.coordinateIso '' R)

def fullIffZeroAndUnits : Prop :=
  ∀ {m : ℕ} (P : PrimeLinearSpace m) (R : Set P.Point),
    IsSubuniverse P.algebraSpec R →
      (R = Set.univ ↔ 0 ∈ R ∧ ∀ c : P.Coordinate, BasicSpec.unit P.toPrimeSpace c ∈ R)

def primeLinearSubalgebra : Prop :=
  ∀ {m : ℕ} {A : Type u} {M : Algebra (OperationIdentitiesSpec.signature m) A}
    {R : Set A} (hR : IsSubuniverse M R),
    BasicSpec.isPrimeLinear M → R.Nonempty → BasicSpec.isPrimeLinear hR.algebra

def congruenceByDifferences : Prop :=
  ∀ {m : ℕ} (P : PrimeLinearSpace m) (θ : Congruence P.algebraSpec),
    ∃ W : ∀ p : P.primes, Submodule (P.Scalar p) (P.Block p),
      ∀ a b : P.Point, θ a b ↔ ∀ p : P.primes, a p - b p ∈ W p

def primeLinearQuotient : Prop :=
  ∀ {m : ℕ} {A : Type u} {M : Algebra (OperationIdentitiesSpec.signature m) A},
    BasicSpec.isPrimeLinear M → ∀ θ : Congruence M, BasicSpec.isPrimeLinear θ.quotientAlgebra

def primeLinearQuotientInfKernels : Prop :=
  ∀ {m : ℕ} {A : Type u} {B : Type v} {C : Type w}
    {M : Algebra (OperationIdentitiesSpec.signature m) A}
    {N : Algebra (OperationIdentitiesSpec.signature m) B}
    {L : Algebra (OperationIdentitiesSpec.signature m) C}
    (f : Hom M N) (g : Hom M L),
    Function.Surjective f → Function.Surjective g →
    BasicSpec.isPrimeLinear N → BasicSpec.isPrimeLinear L →
      BasicSpec.isPrimeLinear (f.ker ⊓ g.ker).quotientAlgebra

end PreservedTablesSpec
end TopicsUA.CSP.Affine
