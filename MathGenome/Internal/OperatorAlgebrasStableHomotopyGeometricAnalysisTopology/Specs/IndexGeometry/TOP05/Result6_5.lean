import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PrimeAdams

open CategoryTheory
universe u
namespace IndexGeometry.TOP05.ModTwoAdamsSpec
open TheoriesSpec AdamsSpec AdamsCompletionSpec TowerSpec.Multiplication PrimeAdamsSpec

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- TOP05-6.5. Include existence of the coefficient model and allow any
such model. In Calculation, page 1 of the derived couples is E₂, at
coordinates (s, s-t), hence in stem t-s. Its Ext presentation uses
normalized cobar cochains. AlgebraicPage identifies these very
cochains and their differential with the reduced graded bar dual.
Each operation from i to t pairs with a cooperation of degree t-i,
so the successive differences plus the coefficient degree give t. The abutment is identified with the limit
of the Moore tower for powers of two. -/
def result : Prop :=
  (∃ (P : Presentation.{u}) (H : Ho.{u}) (R : StableRing P H),
    ModPrime two H ∧ StableComm P H R) ∧
  ∀ (P : Presentation.{u}) (H : Ho.{u}) (R : StableRing P H),
    ModPrime two H → StableComm P H R →
    Cooperations P two H R ∧ ∀ X : Ho.{u},
      (∃ A, CompactSpec.Cell A ∧ FiniteGenerationSpec.Summand (P.comparison.inverse.obj X) A) →
      (∀ s (w : Word P H R X s),
        internalDegree P H R w = (∑ i, w.degrees i) + w.coefficientDegree) ∧
      ∃ (F : Fiber P R) (_ : IsIso F.loc) (D : Resolution F X)
        (V : Data D) (U : Symbols V), Calculation two V U ∧
          ∀ A : ExtPage two V, AlgebraicPage A

end IndexGeometry.TOP05.ModTwoAdamsSpec
