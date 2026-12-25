import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Tuple.Basic

/-! Shared ordered-ring syntax for the three geometry volumes. -/

namespace JointGeometry.OrderedRing

universe u v w

/-- Finite expressions for polynomials in `n` coordinates. -/
inductive Term (A : Type u) (n : ℕ) where
  | const : A → Term A n
  | var : Fin n → Term A n
  | add : Term A n → Term A n → Term A n
  | mul : Term A n → Term A n → Term A n
  | neg : Term A n → Term A n

namespace Term

variable {A : Type u} {B : Type v} {R : Type w} {n m : ℕ}

/-- Interpret the constant symbols and coordinates in a ring. -/
def eval [Ring R] (c : A → R) (x : Fin n → R) : Term A n → R
  | .const a => c a
  | .var i => x i
  | .add p q => eval c x p + eval c x q
  | .mul p q => eval c x p * eval c x q
  | .neg p => -eval c x p

/-- The polynomial denoted by a finite expression. -/
noncomputable def toPolynomial [CommRing A] : Term A n → MvPolynomial (Fin n) A :=
  eval MvPolynomial.C MvPolynomial.X

/-- Simultaneously replace constant symbols and free coordinates by terms. -/
def replace (c : A → Term B m) (s : Fin n → Term B m) : Term A n → Term B m
  | .const a => c a
  | .var i => s i
  | .add p q => .add (replace c s p) (replace c s q)
  | .mul p q => .mul (replace c s p) (replace c s q)
  | .neg p => .neg (replace c s p)

def rename (r : Fin n → Fin m) : Term A n → Term A m :=
  replace .const (.var ∘ r)

end Term

/-- The three sign comparisons to zero. -/
inductive Sign where
  | negative
  | zero
  | positive
  deriving DecidableEq

def Sign.holds {R : Type w} [Zero R] [LT R] : Sign → R → Prop
  | .negative, x => x < 0
  | .zero, x => x = 0
  | .positive, x => 0 < x

/-- Formulas with `n` free coordinates. Each binder adds one last coordinate. -/
inductive Formula (A : Type u) : ℕ → Type u where
  | atom {n} : Sign → Term A n → Formula A n
  | falsum {n} : Formula A n
  | verum {n} : Formula A n
  | neg {n} : Formula A n → Formula A n
  | conj {n} : Formula A n → Formula A n → Formula A n
  | disj {n} : Formula A n → Formula A n → Formula A n
  | ex {n} : Formula A (n + 1) → Formula A n
  | all {n} : Formula A (n + 1) → Formula A n

namespace Formula

variable {A : Type u} {B : Type v} {R : Type w} {n m k : ℕ}

/-- Satisfaction with arbitrary interpretations of the constant symbols. -/
def interpret [Ring R] [LT R] (c : A → R) : {n : ℕ} → Formula A n → (Fin n → R) → Prop
  | _, .atom s p, x => s.holds (p.eval c x)
  | _, .falsum, _ => False
  | _, .verum, _ => True
  | _, .neg φ, x => ¬ interpret c φ x
  | _, .conj φ ψ, x => interpret c φ x ∧ interpret c ψ x
  | _, .disj φ ψ, x => interpret c φ x ∨ interpret c ψ x
  | _, .ex φ, x => ∃ t : R, interpret c φ (Fin.snoc x t)
  | _, .all φ, x => ∀ t : R, interpret c φ (Fin.snoc x t)

/-- Ordered-ring realization with coefficients mapped by a ring homomorphism. -/
def realize [CommRing A] [Ring R] [LT R] (ι : A →+* R) (φ : Formula A n)
    (x : Fin n → R) : Prop :=
  φ.interpret ι x

/-- Insert a fresh final coordinate while retaining the old terms. -/
def liftSubstitution (s : Fin n → Term B m) : Fin (n + 1) → Term B (m + 1) :=
  Fin.lastCases (.var (Fin.last m)) (fun i => (s i).rename Fin.castSucc)

/-- Replace symbols and free coordinates, preserving every bound coordinate. -/
def replace : {n m : ℕ} → Formula A n → (A → Term B m) →
    (Fin n → Term B m) → Formula B m
  | _, _, .atom s p, c, x => .atom s (p.replace c x)
  | _, _, .falsum, _, _ => .falsum
  | _, _, .verum, _, _ => .verum
  | _, _, .neg φ, c, x => .neg (replace φ c x)
  | _, _, .conj φ ψ, c, x => .conj (replace φ c x) (replace ψ c x)
  | _, _, .disj φ ψ, c, x => .disj (replace φ c x) (replace ψ c x)
  | _, _, .ex φ, c, x => .ex (replace φ (fun a => (c a).rename Fin.castSucc) (liftSubstitution x))
  | _, _, .all φ, c, x => .all (replace φ (fun a => (c a).rename Fin.castSucc) (liftSubstitution x))

def subst (φ : Formula A n) (s : Fin n → Term A m) : Formula A m :=
  φ.replace .const s

def rename (φ : Formula A n) (r : Fin n → Fin m) : Formula A m :=
  φ.subst (.var ∘ r)

/-- Turn named parameters into the first `k` free coordinates. -/
def withParameters (φ : Formula (A ⊕ Fin k) n) : Formula A (k + n) :=
  φ.replace (Sum.elim Term.const (Term.var ∘ Fin.castAdd n)) (Term.var ∘ Fin.natAdd k)

/-- Decidable syntactic test for the absence of quantifiers. -/
def isQF : Formula A n → Bool
  | .atom .. | .falsum | .verum => true
  | .neg φ => isQF φ
  | .conj φ ψ | .disj φ ψ => isQF φ && isQF ψ
  | .ex _ | .all _ => false

def IsQF (φ : Formula A n) : Prop := φ.isQF = true

end Formula

/-- Quantifier-free definability with coefficients interpreted by `ι`. -/
def IsSemialgebraicOver {A : Type u} {R : Type w} [CommRing A] [CommRing R] [LT R]
    (ι : A →+* R) {n : ℕ} (S : Set (Fin n → R)) : Prop :=
  ∃ φ : Formula A n, φ.IsQF ∧ ∀ x, x ∈ S ↔ φ.realize ι x

/-- Semialgebraic sets allow parameters from the base field. -/
def IsSemialgebraic {R : Type w} [CommRing R] [LT R] {n : ℕ}
    (S : Set (Fin n → R)) : Prop :=
  IsSemialgebraicOver (RingHom.id R) S

/-- The graph of a map on its specified domain, in input-then-output coordinates. -/
def graphOn {R : Type w} {n m : ℕ} {S : Set (Fin n → R)}
    (f : S → Fin m → R) : Set (Fin (n + m) → R) :=
  Set.range fun x : S => Fin.append x.val (f x)

/-- A map on a specified domain is semialgebraic when its graph is semialgebraic. -/
def IsSemialgebraicMap {R : Type w} [CommRing R] [LT R] {n m : ℕ}
    {S : Set (Fin n → R)} (f : S → Fin m → R) : Prop :=
  IsSemialgebraic (graphOn f)

end JointGeometry.OrderedRing

namespace Specs.GEO13_Syntax

universe u v w

open JointGeometry.OrderedRing

def TermType := Type u → ℕ → Type u
def FormulaType := Type u → ℕ → Type u
def SignType := Type

def TermValue := Term.{u}
def FormulaValue := Formula.{u}
def SignValue := Sign

-- These type specifications deliberately admit distinct universes for the rings.
def SignHoldsType := ∀ {R : Type w} [Zero R] [LT R], Sign → R → Prop
set_option linter.checkUnivs false in
def TermEvalType := ∀ {A : Type u} {R : Type w} {n : ℕ} [Ring R],
  (A → R) → (Fin n → R) → Term A n → R
def ToPolynomialType := ∀ {A : Type u} {n : ℕ} [CommRing A],
  Term A n → MvPolynomial (Fin n) A
set_option linter.checkUnivs false in
def TermReplaceType := ∀ {A : Type u} {B : Type v} {n m : ℕ},
  (A → Term B m) → (Fin n → Term B m) → Term A n → Term B m
def TermRenameType := ∀ {A : Type u} {n m : ℕ},
  (Fin n → Fin m) → Term A n → Term A m
set_option linter.checkUnivs false in
def InterpretType := ∀ {A : Type u} {R : Type w} [Ring R] [LT R],
  (A → R) → ∀ {n : ℕ}, Formula A n → (Fin n → R) → Prop
set_option linter.checkUnivs false in
def RealizeType := ∀ {A : Type u} {R : Type w} {n : ℕ} [CommRing A] [Ring R] [LT R],
  (A →+* R) → Formula A n → (Fin n → R) → Prop
set_option linter.checkUnivs false in
def ReplaceType := ∀ {A : Type u} {B : Type v} {n m : ℕ},
  Formula A n → (A → Term B m) → (Fin n → Term B m) → Formula B m
def SubstType := ∀ {A : Type u} {n m : ℕ},
  Formula A n → (Fin n → Term A m) → Formula A m
def RenameType := ∀ {A : Type u} {n m : ℕ},
  Formula A n → (Fin n → Fin m) → Formula A m
def WithParametersType := ∀ {A : Type u} {n k : ℕ},
  Formula (A ⊕ Fin k) n → Formula A (k + n)
def IsQFType := ∀ {A : Type u} {n : ℕ}, Formula A n → Prop
set_option linter.checkUnivs false in
def SemialgebraicOverType := ∀ {A : Type u} {R : Type w} [CommRing A] [CommRing R] [LT R],
  (A →+* R) → ∀ {n : ℕ}, Set (Fin n → R) → Prop
def SemialgebraicType := ∀ {R : Type w} [CommRing R] [LT R] {n : ℕ},
  Set (Fin n → R) → Prop
def GraphOnType := ∀ {R : Type w} {n m : ℕ} {S : Set (Fin n → R)},
  (S → Fin m → R) → Set (Fin (n + m) → R)
def SemialgebraicMapType := ∀ {R : Type w} [CommRing R] [LT R] {n m : ℕ}
  {S : Set (Fin n → R)}, (S → Fin m → R) → Prop

def EvalToPolynomial : Prop :=
  ∀ {A : Type u} {R : Type w} {n : ℕ} [CommRing A] [CommRing R]
    (ι : A →+* R) (x : Fin n → R) (p : Term A n),
    MvPolynomial.eval₂ ι x p.toPolynomial = p.eval ι x

def ToPolynomialSurjective : Prop :=
  ∀ {A : Type u} {n : ℕ} [CommRing A],
    Function.Surjective (Term.toPolynomial : Term A n → MvPolynomial (Fin n) A)

def InterpretReplace : Prop :=
  ∀ {A : Type u} {B : Type v} {R : Type w} {n m : ℕ} [Ring R] [LT R]
    (φ : Formula A n) (c : A → Term B m) (s : Fin n → Term B m)
    (d : B → R) (x : Fin m → R),
    (φ.replace c s).interpret d x ↔
      φ.interpret (fun a => (c a).eval d x) (fun i => (s i).eval d x)

def RealizeSubst : Prop :=
  ∀ {A : Type u} {R : Type w} {n m : ℕ} [CommRing A] [Ring R] [LT R]
    (φ : Formula A n) (s : Fin n → Term A m) (ι : A →+* R) (x : Fin m → R),
    (φ.subst s).realize ι x ↔ φ.realize ι (fun i => (s i).eval ι x)

def RealizeRename : Prop :=
  ∀ {A : Type u} {R : Type w} {n m : ℕ} [CommRing A] [Ring R] [LT R]
    (φ : Formula A n) (r : Fin n → Fin m) (ι : A →+* R) (x : Fin m → R),
    (φ.rename r).realize ι x ↔ φ.realize ι (x ∘ r)

def RealizeWithParameters : Prop :=
  ∀ {A : Type u} {R : Type w} {k n : ℕ} [CommRing A] [Ring R] [LT R]
    (φ : Formula (A ⊕ Fin k) n) (ι : A →+* R) (a : Fin k → R) (x : Fin n → R),
    φ.withParameters.realize ι (Fin.append a x) ↔ φ.interpret (Sum.elim ι a) x

def IsQFReplace : Prop :=
  ∀ {A : Type u} {B : Type v} {n m : ℕ} (φ : Formula A n)
    (c : A → Term B m) (s : Fin n → Term B m),
    (φ.replace c s).IsQF ↔ φ.IsQF

end Specs.GEO13_Syntax
