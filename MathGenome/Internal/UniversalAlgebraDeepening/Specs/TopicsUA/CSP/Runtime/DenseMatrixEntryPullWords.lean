import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FiniteCSPDecisionProcedure

/-! Independent specifications for dense coefficient access and affine row pullback. -/

namespace TopicsUA.CSP.Runtime.DenseMatrixEntryPullWordsSpec

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open scoped BigOperators

abbrev Word := TimeModelSpec.Word
abbrev Dimensions (P : PrimeSpace) := P.primes → Nat

structure Matrix (K : Type) (a b : Nat) where
  offset : Fin b → K
  coeff : Fin b → Fin a → K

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

/-- Dense-word requests with tags 1 and 5. A listed prime is retained
even when either dimension is zero. -/
inductive Request where
  | entry (P : PrimeSpace) (a : Dimensions P) (M : Dense P a P.dimension)
      (p : P.primes) (i : Fin (P.dimension p)) (j : Fin (a p))
  | pull (P : PrimeSpace) (a : Dimensions P) (M : Dense P a P.dimension) (e : Equation P)

def Request.space : Request → Finset Nat
  | .entry P .. | .pull P .. => P.primes

def Request.encode : Request → Word
  | .entry P a M p i j => TimeModelSpec.unary 1 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDense M ++ TimeModelSpec.unary p.val ++ TimeModelSpec.unary i.val ++ TimeModelSpec.unary j.val
  | .pull P a M e => TimeModelSpec.unary 5 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDense M ++ encodeEquation e

def Request.result : Request → Word
  | .entry _ _ M p i j => true :: TimeModelSpec.unary ((M p).coeff i j).val
  | .pull _ _ M e => true :: encodeEquation (pulledRow M e)

def Request.admissible (m : Nat) (r : Request) : Prop :=
  ∀ p ∈ r.space, p ∣ m - 1

/-- The first three stacks use Boolean symbols. All additional stacks use
their chosen finite work alphabets. -/
abbrev PortAlphabet {Work : Type} (alphabet : Work → Type) : Fin 3 ⊕ Work → Type
  | .inl _ => Bool
  | .inr k => alphabet k

/-- Assemble a TM2 with input and output ports definitionally over Bool. -/
def portMachine {Work Label Control : Type}
    [DecidableEq Work] [Fintype Work] [Fintype Label] [Fintype Control]
    (alphabet : Work → Type) (main : Label) (initial : Control)
    (code : Label → Turing.TM2.Stmt (PortAlphabet alphabet) Label Control) : Turing.FinTM2 where
  K := Fin 3 ⊕ Work
  k₀ := .inl 0
  k₁ := .inl 1
  Γ := PortAlphabet alphabet
  Λ := Label
  main := main
  σ := Control
  initialState := initial
  m := code

/-- A polynomial bit-cost bound for a concrete finite-alphabet Boolean-port
machine on every word, in the canonical initial and halting configurations. -/
def HasPortMachine (run : Word → Word) : Prop :=
  ∃ (Work : Type) (decWork : DecidableEq Work) (finiteWork : Fintype Work)
    (alphabet : Work → Type) (_ : ∀ k, Fintype (alphabet k))
    (Label : Type) (finiteLabel : Fintype Label) (Control : Type) (finiteControl : Fintype Control)
    (main : Label) (initial : Control)
    (code : Label → Turing.TM2.Stmt (PortAlphabet alphabet) Label Control)
    (bound : Polynomial Nat),
    let tm := @portMachine Work Label Control decWork finiteWork finiteLabel finiteControl
      alphabet main initial code
    ∀ w : Word, Nonempty (Turing.TM2OutputsInTime tm w (some (run w)) (bound.eval w.length))

/-- The accepted words are precisely the full encodings of admissible typed
requests. In particular, other tags and extra trailing bits give empty output. -/
def Correct (m : Nat) (run : Word → Word) : Prop :=
  (∀ r : Request, r.admissible m → run r.encode = r.result) ∧
  (∀ w : Word, (¬ ∃ r : Request, r.admissible m ∧ r.encode = w) → run w = [])

def WordSubroutine : Prop :=
  ∀ (m : Nat), 3 ≤ m → ∃ run : Word → Word, HasPortMachine run ∧ Correct m run

end TopicsUA.CSP.Runtime.DenseMatrixEntryPullWordsSpec
