import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FiniteCSPDecisionProcedure

/-! Independent semantics of the dense prime-field word kernels. -/

namespace TopicsUA.CSP.Runtime.DenseMatrixWordsSpec

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open scoped BigOperators

abbrev Word := TimeModelSpec.Word
abbrev Dimensions (P : PrimeSpace) := P.primes → Nat
abbrev Vector (P : PrimeSpace) (n : Dimensions P) := ∀ p : P.primes, Fin (n p) → P.Scalar p

structure Matrix (K : Type) (a b : Nat) where
  offset : Fin b → K
  coeff : Fin b → Fin a → K

def Matrix.eval {K : Type} [CommSemiring K] {a b : Nat}
    (M : Matrix K a b) (x : Fin a → K) : Fin b → K :=
  fun i => M.offset i + ∑ j, M.coeff i j * x j

def Matrix.compose {K : Type} [CommSemiring K] {a b c : Nat}
    (M : Matrix K b c) (N : Matrix K a b) : Matrix K a c :=
  ⟨M.eval N.offset, fun i j => ∑ k, M.coeff i k * N.coeff k j⟩

abbrev Dense (P : PrimeSpace) (a b : Dimensions P) :=
  ∀ p : P.primes, Matrix (P.Scalar p) (a p) (b p)

def pulledRow {P : PrimeSpace} {a : Dimensions P}
    (M : Dense P a P.dimension) (e : Equation P) :
    Equation (⟨P.primes, P.isPrime, a⟩ : PrimeSpace) :=
  let S : PrimeSpace := ⟨P.primes, P.isPrime, a⟩
  match e with
  | .identity => .identity
  | .contradiction => .contradiction
  | .linear p f _ rhs =>
    FiniteDecisionSpec.makeEquation S p
      (rowFunctional (P := S) p (fun j => f (fun i => (M p).coeff i j)))
      (rhs - f (M p).offset)

def encodeList {α : Type*} (encode : α → Word) (xs : List α) : Word :=
  TimeModelSpec.unary xs.length ++ xs.flatMap encode

def encodeVector {P : PrimeSpace} {n : Dimensions P} (x : Vector P n) : Word :=
  (Finset.univ : Finset P.primes).sort.flatMap fun p =>
    (List.finRange (n p)).flatMap fun i => TimeModelSpec.unary (x p i).val

def encodeDimensions (P : PrimeSpace) (n : Dimensions P) : Word :=
  (Finset.univ : Finset P.primes).sort.flatMap fun p => TimeModelSpec.unary (n p)

def encodeSpace (P : PrimeSpace) : Word :=
  encodeList (fun p : P.primes => TimeModelSpec.unary p.val ++ TimeModelSpec.unary (P.dimension p))
    (Finset.univ : Finset P.primes).sort

def encodeDense {P : PrimeSpace} {a b : Dimensions P} (M : Dense P a b) : Word :=
  (Finset.univ : Finset P.primes).sort.flatMap fun p =>
    (List.finRange (b p)).flatMap fun i =>
      TimeModelSpec.unary ((M p).offset i).val ++
        (List.finRange (a p)).flatMap fun j => TimeModelSpec.unary ((M p).coeff i j).val

def encodeEquation {P : PrimeSpace} : Equation P → Word
  | .identity => [false, false]
  | .contradiction => [false, true]
  | .linear p f _ rhs =>
    true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary rhs.val ++
      (List.finRange (P.dimension p)).flatMap fun i => TimeModelSpec.unary (f (Pi.single i 1)).val)

/-- Requests for the dense kernels, with the same tags and block layout as
the prime-field runtime. The prime set may be empty and any dimension may be zero. -/
inductive Request where
  | entry (P : PrimeSpace) (a : Dimensions P) (M : Dense P a P.dimension)
      (p : P.primes) (i : Fin (P.dimension p)) (j : Fin (a p))
  | eval (P : PrimeSpace) (a : Dimensions P) (M : Dense P a P.dimension) (x : Vector P a)
  | compose (P : PrimeSpace) (a b : Dimensions P) (M : Dense P b P.dimension) (N : Dense P a b)
  | pull (P : PrimeSpace) (a : Dimensions P) (M : Dense P a P.dimension) (e : Equation P)

def Request.space : Request → Finset Nat
  | .entry P .. | .eval P .. | .compose P .. | .pull P .. => P.primes

def Request.encode : Request → Word
  | .entry P a M p i j => TimeModelSpec.unary 1 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDense M ++ TimeModelSpec.unary p.val ++ TimeModelSpec.unary i.val ++ TimeModelSpec.unary j.val
  | .eval P a M x => TimeModelSpec.unary 2 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDense M ++ encodeVector x
  | .compose P a b M N => TimeModelSpec.unary 3 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDimensions P b ++ encodeDense M ++ encodeDense N
  | .pull P a M e => TimeModelSpec.unary 5 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDense M ++ encodeEquation e

def Request.result : Request → Word
  | .entry _ _ M p i j => true :: TimeModelSpec.unary ((M p).coeff i j).val
  | .eval _ _ M x => true :: encodeVector (fun p => (M p).eval (x p))
  | .compose _ _ _ M N => true :: encodeDense (fun p => (M p).compose (N p))
  | .pull _ _ M e => true :: encodeEquation (pulledRow M e)

/-- Fix the WNU arity before constructing the machine, so its alphabet can
contain a finite dictionary of residues. Successful records have a true
prefix, even when there are no scalar coordinates. All other words return
the empty word. The time bound is in bits on all inputs. -/
def WordSubroutine : Prop :=
  ∀ (m : Nat), 3 ≤ m →
    let valid := fun r : Request => ∀ p ∈ r.space, p ∣ m - 1
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      (∀ r, valid r → run r.encode = r.result) ∧
      (∀ w, (¬ ∃ r, valid r ∧ r.encode = w) → run w = [])

end TopicsUA.CSP.Runtime.DenseMatrixWordsSpec
