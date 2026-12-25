import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_CADDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax

namespace JointGeometry.Specs.CAD.Truth

open JointGeometry.OrderedRing
open _root_.Specs.JointGeometry.GEO13_Cylinders (stackCell)

inductive Quantifier where
  | ex
  | all

/-- A prefix starts with the free coordinates and appends bound coordinates in order.
The empty prefix begins at the arity of the matrix. -/
inductive Prefix (m : ℕ) : ℕ → Type where
  | done : Prefix m m
  | step {n : ℕ} : Quantifier → Prefix m (n + 1) → Prefix m n

variable {n m : ℕ}

def Prefix.formula : {n : ℕ} → Prefix m n → Formula ℚ m → Formula ℚ n
  | _, .done, matrix => matrix
  | _, .step .ex rest, matrix => .ex (rest.formula matrix)
  | _, .step .all rest, matrix => .all (rest.formula matrix)

def Prefix.existsOnly : {n : ℕ} → Prefix m n → Prop
  | _, .done => True
  | _, .step .ex rest => rest.existsOnly
  | _, .step .all _ => False

def Prefix.restrict {A : Type} : {n : ℕ} → Prefix m n → (Fin m → A) → (Fin n → A)
  | _, .done => id
  | _, .step _ rest => Fin.init ∘ rest.restrict

/-- Concatenate successive parts of a prenex prefix. -/
def Prefix.append {k : ℕ} : {n : ℕ} → Prefix k n → Prefix m k → Prefix m n
  | _, .done, rest => rest
  | _, .step q block, rest => .step q (block.append rest)

/-- The atom polynomials of a quantifier-free matrix. -/
noncomputable def matrixPolynomials : {k : ℕ} → Formula ℚ k → Finset (RationalPolynomial k)
  | _, .atom _ t => {t.toPolynomial}
  | _, .neg f => matrixPolynomials f
  | _, .conj f g | _, .disj f g => matrixPolynomials f ∪ matrixPolynomials g
  | _, _ => ∅

def comparisonSign : Sign → SignType
  | .negative => .neg
  | .zero => .zero
  | .positive => .pos

/-- Evaluate a matrix using exact signs of its atomic polynomial terms. -/
def matrixTruth (signOf : Term ℚ m → SignType) : Formula ℚ m → Bool
  | .atom s t => decide (signOf t = comparisonSign s)
  | .verum => true
  | .neg f => !matrixTruth signOf f
  | .conj f g => matrixTruth signOf f && matrixTruth signOf g
  | .disj f g => matrixTruth signOf f || matrixTruth signOf g
  | _ => false

def entries : SampleChildren n → List (StackIndex × SampleTree n)
  | .nil => []
  | .cons i child rest => (i, child) :: entries rest

def sampleAtRoot : SampleTree n → Sample n
  | .leaf s | .branch s _ _ => s

def realPoint (x : Fin n → RealAlgebraic) : Fin n → ℝ := fun i => (x i : ℝ)

def stackIndex {r : ℕ} : Fin r ⊕ Fin (r + 1) → StackIndex
  | .inl i => .inl i.val
  | .inr j => .inr j.val

/-- The raw tree agrees with the stacks, and exact child samples extend their
parents. Each terminal cell has constant signs for the specified family. -/
def Interprets (family : Finset (RationalPolynomial m)) :
    {n : ℕ} → Prefix m n → SampleTree n → Cell n → (Fin n → RealAlgebraic) → Prop
  | _, .done, .leaf s, cell, x =>
      s.Denotes x ∧ realPoint x ∈ cell.carrier ∧ SignInvariantOn family cell.carrier
  | _, .step _ rest, .branch s count children, cell, x =>
      s.Denotes x ∧ realPoint x ∈ cell.carrier ∧
      ∃ (stack : Stack cell)
        (childAt : Fin stack.count ⊕ Fin (stack.count + 1) → SampleTree _),
        stack.count = count ∧ ((entries children).map Prod.fst).Nodup ∧
        (∀ pair, pair ∈ entries children ↔ ∃ i, pair = (stackIndex i, childAt i)) ∧
        ∀ i, ∃ y, Fin.init y = x ∧
          Interprets family rest (childAt i) (stackCell stack i) y
  | _, _, _, _, _ => False

/-- The sign reader can read checked labels or recompute signs by exact algebraic
arithmetic. It is only used at the matrix level. -/
abbrev SignReader (m : ℕ) := Sample m → Term ℚ m → SignType

/-- Only signs used at the terminal samples of this subtree need to be exact. -/
def ExactSigns (matrix : Formula ℚ m) (read : SignReader m) :
    {n : ℕ} → Prefix m n → SampleTree n → Prop
  | _, .done, .leaf s =>
      ∀ x, s.Denotes x → ∀ t : Term ℚ m, t.toPolynomial ∈ matrixPolynomials matrix →
        read s t = polynomialSign t.toPolynomial (realPoint x)
  | _, .step _ rest, .branch _ _ children =>
      ∀ pair ∈ entries children, ExactSigns matrix read rest pair.2
  | _, _, _ => False

/-- A finite bottom-up evaluation on the raw records, ignoring proposed truth labels. -/
def truth (read : SignReader m) (matrix : Formula ℚ m) :
    {n : ℕ} → Prefix m n → SampleTree n → Bool
  | _, .done, .leaf s => matrixTruth (read s) matrix
  | _, .step q rest, .branch _ _ children =>
      match q with
      | .ex => (entries children).any (fun pair => truth read matrix rest pair.2)
      | .all => (entries children).all (fun pair => truth read matrix rest pair.2)
  | _, _, _ => false

/-- Select the first true child when processing an existential binder. -/
def firstTrueChild (read : SignReader m) (matrix : Formula ℚ m)
    (rest : Prefix m (n + 1)) (children : SampleChildren (n + 1)) :
    Option (StackIndex × SampleTree (n + 1)) :=
  (entries children).find? (fun pair => truth read matrix rest pair.2)

/-- Follow an entirely existential suffix to its first true terminal sample. -/
def witness (read : SignReader m) (matrix : Formula ℚ m) :
    {n : ℕ} → Prefix m n → SampleTree n → Option (Sample m)
  | _, .done, .leaf s => if matrixTruth (read s) matrix then some s else none
  | _, .step .ex rest, .branch _ _ children =>
      (firstTrueChild read matrix rest children).bind
        (fun pair => witness read matrix rest pair.2)
  | _, _, _ => none

/-- Follow a specified initial existential block and return the subtree at its
end. The remaining prefix may contain either kind of quantifier. -/
def blockWitness {k : ℕ} (read : SignReader m) (matrix : Formula ℚ m)
    (rest : Prefix m k) : {n : ℕ} → Prefix k n → SampleTree n → Option (SampleTree k)
  | _, .done, tree => if truth read matrix rest tree then some tree else none
  | _, .step .ex block, .branch _ _ children =>
      (firstTrueChild read matrix (block.append rest) children).bind
        (fun pair => blockWitness read matrix rest block pair.2)
  | _, _, _ => none

def TruthStatement : Prop :=
  ∀ {n m} (pre : Prefix m n) (matrix : Formula ℚ m) (read : SignReader m)
    (tree : SampleTree n) (cell : Cell n) (a : Fin n → RealAlgebraic),
    matrix.IsQF → ExactSigns matrix read pre tree →
    Interprets (matrixPolynomials matrix) pre tree cell a →
    ∀ x ∈ cell.carrier,
      truth read matrix pre tree = true ↔ (pre.formula matrix).realize (algebraMap ℚ ℝ) x

def FirstTrueChildStatement : Prop :=
  ∀ {n m} (rest : Prefix m (n + 1)) (matrix : Formula ℚ m) (read : SignReader m)
    (s : Sample n) (count : ℕ) (children : SampleChildren (n + 1))
    (cell : Cell n) (a : Fin n → RealAlgebraic),
    matrix.IsQF → ExactSigns matrix read (.step .ex rest) (.branch s count children) →
    Interprets (matrixPolynomials matrix) (.step .ex rest) (.branch s count children) cell a →
    ((firstTrueChild read matrix rest children).isSome = true ↔
      ((Prefix.step .ex rest).formula matrix).realize (algebraMap ℚ ℝ) (realPoint a)) ∧
    ∀ pair, firstTrueChild read matrix rest children = some pair →
      pair ∈ entries children ∧ ∃ y : Fin (n + 1) → RealAlgebraic,
        (sampleAtRoot pair.2).Denotes y ∧ Fin.init y = a ∧
          (rest.formula matrix).realize (algebraMap ℚ ℝ) (realPoint y)

def WitnessStatement : Prop :=
  ∀ {n m} (pre : Prefix m n) (matrix : Formula ℚ m) (read : SignReader m)
    (tree : SampleTree n) (cell : Cell n) (a : Fin n → RealAlgebraic),
    matrix.IsQF → ExactSigns matrix read pre tree → pre.existsOnly →
    Interprets (matrixPolynomials matrix) pre tree cell a →
    ((witness read matrix pre tree).isSome = true ↔
      (pre.formula matrix).realize (algebraMap ℚ ℝ) (realPoint a)) ∧
    ∀ sample, witness read matrix pre tree = some sample →
      ∃ y : Fin m → RealAlgebraic, sample.Denotes y ∧ pre.restrict y = a ∧
        matrix.realize (algebraMap ℚ ℝ) (realPoint y)

def BlockWitnessStatement : Prop :=
  ∀ {n m k} (block : Prefix k n) (rest : Prefix m k) (matrix : Formula ℚ m)
    (read : SignReader m) (tree : SampleTree n) (cell : Cell n) (a : Fin n → RealAlgebraic),
    matrix.IsQF → ExactSigns matrix read (block.append rest) tree → block.existsOnly →
    Interprets (matrixPolynomials matrix) (block.append rest) tree cell a →
    ((blockWitness read matrix rest block tree).isSome = true ↔
      ((block.append rest).formula matrix).realize (algebraMap ℚ ℝ) (realPoint a)) ∧
    ∀ subtree, blockWitness read matrix rest block tree = some subtree →
      ∃ (endCell : Cell k) (b : Fin k → RealAlgebraic),
        block.restrict b = a ∧ (sampleAtRoot subtree).Denotes b ∧
        Interprets (matrixPolynomials matrix) rest subtree endCell b ∧
        ExactSigns matrix read rest subtree ∧
        (rest.formula matrix).realize (algebraMap ℚ ℝ) (realPoint b)

def BlockWitnessType := ∀ {m k : ℕ}, SignReader m → Formula ℚ m → Prefix m k →
  ∀ {n : ℕ}, Prefix k n → SampleTree n → Option (SampleTree k)

def MatrixTruthType := ∀ {m : ℕ}, (Term ℚ m → SignType) → Formula ℚ m → Bool
def TruthType := ∀ {m : ℕ}, SignReader m → Formula ℚ m →
  ∀ {n : ℕ}, Prefix m n → SampleTree n → Bool
def FirstTrueChildType := ∀ {n m : ℕ}, SignReader m → Formula ℚ m →
  Prefix m (n + 1) → SampleChildren (n + 1) → Option (StackIndex × SampleTree (n + 1))
def WitnessType := ∀ {m : ℕ}, SignReader m → Formula ℚ m →
  ∀ {n : ℕ}, Prefix m n → SampleTree n → Option (Sample m)

end JointGeometry.Specs.CAD.Truth
