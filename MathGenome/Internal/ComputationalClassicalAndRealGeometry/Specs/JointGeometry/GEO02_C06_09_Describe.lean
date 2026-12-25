import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_08_Lift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax

namespace JointGeometry.Specs.CADDescribe

open CAD CADLift CADProjection OrderedRing VariableBlocks
open _root_.Specs.JointGeometry.GEO13_Cylinders (pointCell stackCell)
open scoped BigOperators

abbrev SignedFamily (n : ℕ) := List (Code n × SignType)

def signTest : SignType → OrderedRing.Sign
  | .neg => .negative
  | .zero => .zero
  | .pos => .positive

def powerTerm {n : ℕ} (t : Term ℚ n) : ℕ → Term ℚ n
  | 0 => .const 1
  | k + 1 => .mul t (powerTerm t k)

/-- Convert the finite coefficient list directly to ordered-ring syntax. -/
def polynomialTerm {n : ℕ} (p : Code n) : Term ℚ n :=
  p.foldr (fun (a, c) rest =>
    .add (.mul (.const c) ((List.finRange n).foldr
      (fun i t => .mul (powerTerm (.var i) (a i)) t) (.const 1))) rest) (.const 0)

def signFormula {n : ℕ} (labels : SignedFamily n) : Formula ℚ n :=
  labels.foldr (fun (p, s) rest => .conj (.atom (signTest s) (polynomialTerm p)) rest) .verum

def extendFormulaType := ∀ {n : ℕ}, Formula ℚ n → SignedFamily (n + 1) → Formula ℚ (n + 1)

def extendFormula : extendFormulaType :=
  fun parent labels => .conj (parent.rename Fin.castSucc) (signFormula labels)

/-- The sign lists on a path from the zero-dimensional root to a cell. -/
inductive SignPath : ℕ → Type
  | zero : SignPath 0
  | step {n : ℕ} : SignPath n → SignedFamily (n + 1) → SignPath (n + 1)

def describeType := ∀ {n : ℕ}, SignPath n → Formula ℚ n

def describe : describeType
  | _, .zero => .verum
  | _, .step path labels => extendFormula (describe path) labels

/-- Every member of the derivative closure is listed, including those that
specialize to zero. The listed signs are the signs at the recorded sample. -/
def RecordsSigns {n : ℕ} (labels : SignedFamily n) (hs : Finset (RationalPolynomial n))
    (sample : Fin n → ℝ) : Prop :=
  (∀ p, p ∈ hs ↔ ∃ entry ∈ labels, Code.denote entry.1 = p) ∧
  ∀ entry ∈ labels, polynomialSign (Code.denote entry.1) sample = entry.2

/-- The geometric root condition for the stack produced by full product-minor lifting. -/
def HasLiftCuts {n : ℕ} (fs : Finset (RationalPolynomial (n + 1))) {base : Cell n}
    (s : Stack base) : Prop :=
  ∀ x : base.carrier, Set.range (fun i => s.cut i x) =
    (specializeLastValue x.val (∏ p ∈ activeMembers fs base, p)).rootSet ℝ

/-- Exactness of the executable extension, uniformly over the entire base cell. -/
def extendExact : Prop :=
  ∀ {n : ℕ} (fs : Finset (RationalPolynomial (n + 1))) {base : Cell n}
    (s : Stack base) (i : Fin s.count ⊕ Fin (s.count + 1)),
    SignInvariantOn (project fs) base.carrier →
    HasLiftCuts fs s →
    SignInvariantOn (derivativeClosure fs) (stackCell s i).carrier →
    ∀ (sample : Fin (n + 1) → ℝ), sample ∈ (stackCell s i).carrier →
    ∀ (labels : SignedFamily (n + 1)), RecordsSigns labels (derivativeClosure fs) sample →
    ∀ (parent : Formula ℚ n), parent.IsQF →
    (∀ x, parent.realize (algebraMap ℚ ℝ) x ↔ x ∈ base.carrier) →
    (extendFormula parent labels).IsQF ∧
      ∀ z, (extendFormula parent labels).realize (algebraMap ℚ ℝ) z ↔
        z ∈ (stackCell s i).carrier

/-- A geometric path from the unique initial cell through the projected families.
The sign lists come from samples of the specified cells. -/
inductive Describes : {n : ℕ} → SignPath n → Finset (RationalPolynomial n) → Cell n → Prop
  | zero (fs : Finset (RationalPolynomial 0)) : Describes .zero fs (pointCell ℝ)
  | step {n : ℕ} {path : SignPath n} {base : Cell n}
      {fs : Finset (RationalPolynomial (n + 1))} (s : Stack base)
      (i : Fin s.count ⊕ Fin (s.count + 1))
      {sample : Fin (n + 1) → ℝ} {labels : SignedFamily (n + 1)} :
      Describes path (project fs) base →
      SignInvariantOn (project fs) base.carrier →
      HasLiftCuts fs s →
      SignInvariantOn (derivativeClosure fs) (stackCell s i).carrier →
      sample ∈ (stackCell s i).carrier →
      RecordsSigns labels (derivativeClosure fs) sample →
      Describes (.step path labels) fs (stackCell s i)

def describeExact : Prop :=
  ∀ {n : ℕ} {path : SignPath n} {fs : Finset (RationalPolynomial n)} {cell : Cell n},
    Describes path fs cell →
    (describe path).IsQF ∧
      ∀ z, (describe path).realize (algebraMap ℚ ℝ) z ↔ z ∈ cell.carrier

end JointGeometry.Specs.CADDescribe
