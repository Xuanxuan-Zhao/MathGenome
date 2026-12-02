import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries

namespace TopicsUA.CSP.Runtime.EliminationWordsSpec

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec

abbrev Word := TimeModelSpec.Word

def encodeSpace (P : PrimeSpace) : Word :=
  let ps := (Finset.univ : Finset P.primes).sort
  TimeModelSpec.unary ps.length ++ ps.flatMap fun p =>
    TimeModelSpec.unary p.val ++ TimeModelSpec.unary (P.dimension p)

def encodeEquation {P : PrimeSpace} : Equation P → Word
  | .identity => [false, false]
  | .contradiction => [false, true]
  | .linear p f _ rhs =>
    true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary rhs.val ++
      (List.finRange (P.dimension p)).flatMap fun i => TimeModelSpec.unary (f (Pi.single i 1)).val)

def encodeInput (P : PrimeSpace) (rows : List (Equation P)) : Word :=
  TimeModelSpec.unary 4 ++ encodeSpace P ++ TimeModelSpec.unary rows.length ++
    rows.flatMap encodeEquation

def encodeChart {P : PrimeSpace} (C : Chart P) : Word :=
  ((MembershipQuerySpec.coordinates P).map fun c => decide (c ∈ C.free)) ++
    (Finset.univ : Finset P.primes).sort.flatMap fun p =>
      (List.finRange (P.dimension p)).flatMap fun i =>
        TimeModelSpec.unary (C.base p i).val ++
          (List.finRange ((projectionSpace P C.free).dimension p)).flatMap fun j =>
            TimeModelSpec.unary (C.linear p (Pi.single j 1) i).val

def encodeResult (P : PrimeSpace) (rows : List (Equation P)) : Word :=
  true :: (match eliminate P rows with
    | none => [false]
    | some C => true :: encodeChart C)

/-- The time bound and the canonical stopping configuration are for every bit
word, including ill-formed words and words with trailing bits. -/
def WordSubroutine : Prop :=
  ∀ (m : Nat), 3 ≤ m →
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      (∀ (P : PrimeSpace) (rows : List (Equation P)), (∀ p ∈ P.primes, p ∣ m - 1) →
        run (encodeInput P rows) = encodeResult P rows) ∧
      (∀ w, (¬ ∃ (P : PrimeSpace) (rows : List (Equation P)),
        (∀ p ∈ P.primes, p ∣ m - 1) ∧ encodeInput P rows = w) → run w = [])

end TopicsUA.CSP.Runtime.EliminationWordsSpec
