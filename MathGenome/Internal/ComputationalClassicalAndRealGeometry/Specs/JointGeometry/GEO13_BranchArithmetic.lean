import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SignTests
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative

namespace Specs.JointGeometry.GEO13_BranchArithmetic

open Polynomial
open Specs.JointGeometry.GEO13_SignTests (SignTestTree)

universe u v

/-- Scalar arithmetic syntax over integer constants and the fixed input coordinates. -/
inductive Expr (n : ℕ)
  | input : Fin n → Expr n
  | int : ℤ → Expr n
  | add : Expr n → Expr n → Expr n
  | sub : Expr n → Expr n → Expr n
  | mul : Expr n → Expr n → Expr n
  | div : Expr n → Expr n → Expr n

variable {n : ℕ} {α : Type u} {F : Type v}

def Expr.eval [Field F] (x : Fin n → F) : Expr n → F
  | .input i => x i
  | .int a => a
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
  | .div a b => a.eval x / b.eval x

def Expr.Safe [Field F] (x : Fin n → F) : Expr n → Prop
  | .input _ | .int _ => True
  | .add a b | .sub a b | .mul a b => a.Safe x ∧ b.Safe x
  | .div a b => a.Safe x ∧ b.Safe x ∧ b.eval x ≠ 0

/-- Executable syntax for integer polynomials. -/
inductive PolyExpr (n : ℕ)
  | input : Fin n → PolyExpr n
  | int : ℤ → PolyExpr n
  | add : PolyExpr n → PolyExpr n → PolyExpr n
  | sub : PolyExpr n → PolyExpr n → PolyExpr n
  | mul : PolyExpr n → PolyExpr n → PolyExpr n

noncomputable def PolyExpr.denote : PolyExpr n → MvPolynomial (Fin n) ℤ
  | .input i => MvPolynomial.X i
  | .int a => MvPolynomial.C a
  | .add a b => a.denote + b.denote
  | .sub a b => a.denote - b.denote
  | .mul a b => a.denote * b.denote

def Expr.fraction : Expr n → PolyExpr n × PolyExpr n
  | .input i => (.input i, .int 1)
  | .int a => (.int a, .int 1)
  | .add a b =>
      let (p, q) := a.fraction
      let (r, s) := b.fraction
      ((p.mul s).add (r.mul q), q.mul s)
  | .sub a b =>
      let (p, q) := a.fraction
      let (r, s) := b.fraction
      ((p.mul s).sub (r.mul q), q.mul s)
  | .mul a b =>
      let (p, q) := a.fraction
      let (r, s) := b.fraction
      (p.mul r, q.mul s)
  | .div a b =>
      let (p, q) := a.fraction
      let (r, s) := b.fraction
      (p.mul s, q.mul r)

/-- A finite arithmetic program with arithmetic expressions at tests. -/
inductive Program (n : ℕ) (α : Type u)
  | leaf : α → Program n α
  | test : Expr n → Program n α → Program n α → Program n α → Program n α

inductive PolynomialTree (n : ℕ) (α : Type u)
  | leaf : α → PolynomialTree n α
  | test : PolyExpr n → PolynomialTree n α → PolynomialTree n α → PolynomialTree n α →
      PolynomialTree n α

noncomputable def PolynomialTree.denote : PolynomialTree n α → SignTestTree n α
  | .leaf a => .leaf a
  | .test e l z r => .test e.denote l.denote z.denote r.denote

namespace Program

def bind {β : Type v} (t : Program n α) (k : α → Program n β) : Program n β :=
  match t with
  | .leaf a => k a
  | .test e l z r => .test e (l.bind k) (z.bind k) (r.bind k)

def eval [Field F] [LinearOrder F] (x : Fin n → F) : Program n α → α
  | .leaf a => a
  | .test e l z r =>
      match SignType.sign (e.eval x) with
      | .neg => l.eval x
      | .zero => z.eval x
      | .pos => r.eval x

def Safe [Field F] [LinearOrder F] (x : Fin n → F) (ok : α → Prop) : Program n α → Prop
  | .leaf a => ok a
  | .test e l z r =>
      e.Safe x ∧
        match SignType.sign (e.eval x) with
        | .neg => l.Safe x ok
        | .zero => z.Safe x ok
        | .pos => r.Safe x ok

def compileSyntax : Program n α → PolynomialTree n α
  | .leaf a => .leaf a
  | .test e l z r =>
      let (p, q) := e.fraction
      .test (p.mul q) l.compileSyntax z.compileSyntax r.compileSyntax

noncomputable def compile (t : Program n α) : SignTestTree n α := t.compileSyntax.denote

def depth : Program n α → ℕ
  | .leaf _ => 0
  | .test _ l z r => 1 + max l.depth (max z.depth r.depth)

end Program

def compileCorrectStatement : Prop :=
  ∀ {n : ℕ} {α : Type u} {F : Type v} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : Fin n → F) (t : Program n α), t.Safe x (fun _ => True) →
      t.compile.eval x = t.eval x

abbrev Coefficients (n : ℕ) := ℕ → Expr n

def Coefficients.Rep [Field F] (x : Fin n → F) (a : Coefficients n) (p : F[X]) : Prop :=
  ∀ i, (a i).Safe x ∧ (a i).eval x = p.coeff i

def fromList (a : List (Expr n)) : Coefficients n :=
  fun i => a[i]?.getD (.int 0)

noncomputable def asPolynomial [Field F] (x : Fin n → F) (a : List (Expr n)) : F[X] :=
  ∑ i ∈ Finset.range a.length, monomial i ((fromList a i).eval x)

def degreeProgram (a : Coefficients n) : ℕ → Program n (Option ℕ)
  | 0 => .test (a 0) (.leaf (some 0)) (.leaf none) (.leaf (some 0))
  | k + 1 => .test (a (k + 1)) (.leaf (some (k + 1))) (degreeProgram a k)
      (.leaf (some (k + 1)))

def productCoefficients : List (Coefficients n) → Coefficients n
  | [] => fun i => .int (if i = 0 then 1 else 0)
  | a :: rest => fun i =>
      ((List.range (i + 1)).map fun j => (a j).mul (productCoefficients rest (i - j))).foldr
        Expr.add (.int 0)

/-- Cancel the coefficients at degrees d+k-1, ..., d in that order. -/
def divideLoop (b : Coefficients n) (d : ℕ) :
    ℕ → Coefficients n → Coefficients n × Coefficients n
  | 0, a => (fun _ => .int 0, a)
  | k + 1, a =>
      let c := (a (d + k)).div (b d)
      let reduced : Coefficients n := fun i =>
        (a i).sub (if k ≤ i then (b (i - k)).mul c else .int 0)
      let (q, r) := divideLoop b d k reduced
      (fun i => (q i).add (if i = k then c else .int 0), r)

def divide (a b : Coefficients n) (D d : ℕ) : Coefficients n × Coefficients n :=
  divideLoop b d (D + 1 - d) a

def gcdProgram (D : ℕ) :
    ℕ → Coefficients n → Coefficients n → Program n (Coefficients n)
  | 0, a, _ => .leaf a
  | k + 1, a, b => (degreeProgram b D).bind fun
      | none => .leaf a
      | some d => gcdProgram D k b (divide a b D d).2

def derivativeCoefficients (a : Coefficients n) : Coefficients n :=
  fun i => (a (i + 1)).mul (.int (Int.ofNat (i + 1)))

/-- The zero input has the empty output. On nonzero input the output contains
the coefficients of the monic square-free part in ascending order. -/
def squarefreeProgram (a : Coefficients n) (D : ℕ) : Program n (List (Expr n)) :=
  (gcdProgram D (D + 1) a (derivativeCoefficients a)).bind fun g =>
    (degreeProgram g D).bind fun
      | none => .leaf []
      | some d =>
          let q := (divide a g D d).1
          (degreeProgram q D).bind fun
            | none => .leaf []
            | some e => .leaf ((List.range (e + 1)).map fun i => (q i).div (q e))

noncomputable def monicSquarefreePart [Field F] [DecidableEq F] (p : F[X]) : F[X] :=
  let q := p / EuclideanDomain.gcd p.derivative p
  q * C q.leadingCoeff⁻¹

def degreeProgramStatement : Prop :=
  ∀ {n : ℕ} {F : Type v} [Field F] [LinearOrder F] (x : Fin n → F)
    (a : Coefficients n) (D : ℕ) (p : F[X]),
    a.Rep x p → p.degree ≤ D →
      (degreeProgram a D).Safe x (fun d => (d : WithBot ℕ) = p.degree) ∧
      (degreeProgram a D).depth ≤ D + 1

def productCoefficientsStatement : Prop :=
  ∀ {n : ℕ} {F : Type v} [Field F] (x : Fin n → F)
    (factors : List (Coefficients n × F[X])),
    (∀ z ∈ factors, z.1.Rep x z.2) →
      (productCoefficients (factors.map Prod.fst)).Rep x (factors.map Prod.snd).prod

def squarefreeProgramStatement : Prop :=
  ∀ {n : ℕ} {F : Type v} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [DecidableEq F]
    (x : Fin n → F) (a : Coefficients n) (D : ℕ) (p : F[X]),
    a.Rep x p → p.degree ≤ D →
      (squarefreeProgram a D).Safe x (fun out =>
        (∀ e ∈ out, e.Safe x) ∧
        (p = 0 → out = []) ∧
        (p ≠ 0 → let S := asPolynomial x out
          S = monicSquarefreePart p ∧ S.Monic ∧ Squarefree S ∧
          ∀ t : F, S.IsRoot t ↔ p.IsRoot t)) ∧
      (squarefreeProgram a D).depth ≤ (D + 3) * (D + 1)

/-- A block of coefficients of degree bound d has d+1 inputs. -/
def inputCount (bounds : List ℕ) : ℕ := (bounds.map (· + 1)).sum

def inputBlocks (bounds : List ℕ) : List (List (Expr (inputCount bounds))) :=
  let rec go (offset : ℕ) : List ℕ → List (List (Expr (inputCount bounds)))
    | [] => []
    | d :: ds =>
        ((List.range (d + 1)).map fun i =>
          if h : offset + i < inputCount bounds then .input ⟨offset + i, h⟩ else .int 0) ::
        go (offset + (d + 1)) ds
  go 0 bounds

/-- Discard the identically zero factors before forming the product. -/
def nonzeroProductProgram (D : ℕ) :
    List (List (Expr n)) → Program n (List (Coefficients n))
  | [] => .leaf []
  | a :: rest =>
      (degreeProgram (fromList a) D).bind fun d =>
        (nonzeroProductProgram D rest).bind fun tail =>
          .leaf (if d.isSome then fromList a :: tail else tail)

def preprocessingProgram (bounds : List ℕ) :
    Program (inputCount bounds) (List (Expr (inputCount bounds))) :=
  let D := bounds.sum
  (nonzeroProductProgram D (inputBlocks bounds)).bind fun factors =>
    squarefreeProgram (productCoefficients factors) D

/-- Generate a coefficient decision tree directly from the list of degree bounds. -/
def preprocessingSyntax (bounds : List ℕ) :
    PolynomialTree (inputCount bounds) (List (Expr (inputCount bounds))) :=
  (preprocessingProgram bounds).compileSyntax

noncomputable def preprocessingTree (bounds : List ℕ) :=
  (preprocessingSyntax bounds).denote

def preprocessingStatement : Prop :=
  ∀ {F : Type v} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [DecidableEq F]
    (bounds : List ℕ) (x : Fin (inputCount bounds) → F),
    let polys := (inputBlocks bounds).map (asPolynomial x)
    let p := (polys.filter (· ≠ 0)).prod
    let out := (preprocessingTree bounds).eval x
    (∀ e ∈ out, e.Safe x) ∧
    let S := asPolynomial x out
    S = monicSquarefreePart p ∧ S.Monic ∧ Squarefree S ∧
      ∀ t : F, S.IsRoot t ↔ ∃ q ∈ polys, q ≠ 0 ∧ q.IsRoot t

def inputLayoutStatement : Prop :=
  ∀ bounds : List ℕ,
    (inputBlocks bounds).map List.length = bounds.map (· + 1) ∧
    (inputBlocks bounds).flatten = List.ofFn (Expr.input : Fin (inputCount bounds) → _)

/-- Count unit-cost scalar operations, counting a fetch or constant as one step. -/
def Expr.steps : Expr n → ℕ
  | .input _ | .int _ => 1
  | .add a b | .sub a b | .mul a b | .div a b => a.steps + b.steps + 1

def PolyExpr.steps : PolyExpr n → ℕ
  | .input _ | .int _ => 1
  | .add a b | .sub a b | .mul a b => a.steps + b.steps + 1

def PolynomialTree.stepBound (leafCost : α → ℕ) : PolynomialTree n α → ℕ
  | .leaf a => leafCost a
  | .test e l z r =>
      e.steps + 1 + max (l.stepBound leafCost) (max (z.stepBound leafCost) (r.stepBound leafCost))

noncomputable def PolynomialTree.stepsAt [Field F] [LinearOrder F] (x : Fin n → F)
    (leafCost : α → ℕ) : PolynomialTree n α → ℕ
  | .leaf a => leafCost a
  | .test e l z r => e.steps + 1 +
      match SignType.sign (e.denote.eval₂ (Int.castRingHom F) x) with
      | .neg => l.stepsAt x leafCost
      | .zero => z.stepsAt x leafCost
      | .pos => r.stepsAt x leafCost

def preprocessingStepBound (bounds : List ℕ) : ℕ :=
  (preprocessingSyntax bounds).stepBound fun out => (out.map Expr.steps).sum

def preprocessingBoundStatement : Prop :=
  ∀ {F : Type v} [Field F] [LinearOrder F]
    (bounds : List ℕ) (x : Fin (inputCount bounds) → F),
    (preprocessingSyntax bounds).stepsAt x (fun out => (out.map Expr.steps).sum) ≤
      preprocessingStepBound bounds

def preprocessingStepBoundType : Type := List ℕ → ℕ

def compileSyntaxType : Type (u + 1) :=
  ∀ {n : ℕ} {α : Type u}, Program n α → PolynomialTree n α

def degreeProgramType : Type := ∀ {n : ℕ}, Coefficients n → ℕ → Program n (Option ℕ)

def productCoefficientsType : Type := ∀ {n : ℕ}, List (Coefficients n) → Coefficients n

def squarefreeProgramType : Type :=
  ∀ {n : ℕ}, Coefficients n → ℕ → Program n (List (Expr n))

def preprocessingSyntaxType : Type :=
  (bounds : List ℕ) → PolynomialTree (inputCount bounds) (List (Expr (inputCount bounds)))

end Specs.JointGeometry.GEO13_BranchArithmetic
