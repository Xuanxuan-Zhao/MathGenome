import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.Basic

/-! Independent semantics of the dense prime-field word kernels. -/

namespace TopicsUA.CSP.Runtime.DenseMatrixEvalComposeWordsSpec

open Affine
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

/-- Requests for the dense kernels, with the same tags and block layout as
the prime-field runtime. The prime set may be empty and any dimension may be zero. -/
inductive Request where
  | eval (P : PrimeSpace) (a : Dimensions P) (M : Dense P a P.dimension) (x : Vector P a)
  | compose (P : PrimeSpace) (a b : Dimensions P) (M : Dense P b P.dimension) (N : Dense P a b)

def Request.space : Request → Finset Nat
  | .eval P .. | .compose P .. => P.primes

def Request.encode : Request → Word
  | .eval P a M x => TimeModelSpec.unary 2 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDense M ++ encodeVector x
  | .compose P a b M N => TimeModelSpec.unary 3 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDimensions P b ++ encodeDense M ++ encodeDense N

def Request.result : Request → Word
  | .eval _ _ M x => true :: encodeVector (fun p => (M p).eval (x p))
  | .compose _ _ _ M N => true :: encodeDense (fun p => (M p).compose (N p))

/-- Every listed prime must be allowed, including primes of empty blocks. -/
def Request.admissible (m : Nat) (r : Request) : Prop :=
  ∀ p ∈ r.space, p ∣ m - 1

/-- The three Boolean stacks are shared with the word-kernel dispatcher. -/
abbrev PortAlphabet {Work : Type} (workAlphabet : Work → Type) : Sum (Fin 3) Work → Type
  | .inl _ => Bool
  | .inr key => workAlphabet key

def portMachine (Work : Type) [DecidableEq Work] [Fintype Work]
    (workAlphabet : Work → Type) (Label Control : Type) [Fintype Label] [Fintype Control]
    (main : Label) (initialState : Control)
    (stmt : Label → Turing.TM2.Stmt (PortAlphabet workAlphabet) Label Control) :
    Turing.FinTM2 where
  K := Sum (Fin 3) Work
  k₀ := .inl 0
  k₁ := .inl 1
  Γ := PortAlphabet workAlphabet
  Λ := Label
  main := main
  σ := Control
  initialState := initialState
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := stmt

/-- Exact raw-word behavior with canonical halting configurations and a
polynomial bound in the input bit length on all words. -/
def WordSubroutine : Prop :=
  ∀ (m : Nat), 3 ≤ m →
    ∃ (Work : Type) (workEq : DecidableEq Work) (workFin : Fintype Work)
      (workAlphabet : Work → Type) (_ : ∀ key, Fintype (workAlphabet key))
      (Label Control : Type) (labelFin : Fintype Label) (controlFin : Fintype Control)
      (main : Label) (initialState : Control)
      (stmt : Label → Turing.TM2.Stmt (PortAlphabet workAlphabet) Label Control)
      (time : Polynomial Nat) (run : Word → Word),
      let tm := @portMachine Work workEq workFin workAlphabet Label Control labelFin controlFin
        main initialState stmt
      (∀ w : Word, Nonempty (Turing.TM2OutputsInTime tm w (some (run w))
        (time.eval w.length))) ∧
      (∀ r : Request, r.admissible m → run r.encode = r.result) ∧
      (∀ w, (¬ ∃ r : Request, r.admissible m ∧ r.encode = w) → run w = [])

/-- A bound for materialization even when the intermediate dimension is zero. -/
def EncodeDenseLength : Prop :=
  ∀ {P : PrimeSpace} {a b : Dimensions P} (M : Dense P a b)
    (n bound : Nat), (∀ p : P.primes, p.val ≤ bound) →
    (∀ p, a p ≤ n) → (∀ p, b p ≤ n) →
    (encodeDense M).length ≤ P.primes.card * (n * ((n + 1) * bound))

def ComposeResultLength : Prop :=
  ∀ {m : Nat}, 3 ≤ m →
    ∀ {P : PrimeSpace} {a b : Dimensions P} (M : Dense P b P.dimension) (N : Dense P a b),
      let r := Request.compose P a b M N
      r.admissible m →
      r.result.length ≤ 1 + P.primes.card * (r.encode.length * ((r.encode.length + 1) * m))

end TopicsUA.CSP.Runtime.DenseMatrixEvalComposeWordsSpec
