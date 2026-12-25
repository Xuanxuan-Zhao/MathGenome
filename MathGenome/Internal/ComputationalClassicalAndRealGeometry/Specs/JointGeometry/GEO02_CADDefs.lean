import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_AlgebraicDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_VariableBlocks
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cylinders
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Projection data and exact sample records for rational CAD over the reals. -/

namespace JointGeometry.Specs.CAD

open Polynomial
open Finset
open scoped BigOperators

abbrev RationalPolynomial (n : ℕ) := MvPolynomial (Fin n) ℚ

abbrev Cell (n : ℕ) := _root_.Specs.JointGeometry.GEO13_Cylinders.Cell ℝ n
abbrev Stack {n : ℕ} (base : Cell n) :=
  _root_.Specs.JointGeometry.GEO13_Cylinders.Stack base
abbrev CylindricalDecomposition (n : ℕ) :=
  _root_.Specs.JointGeometry.GEO13_Cylinders.CylindricalDecomposition ℝ n

/-- The sign of a rational polynomial at a real point. -/
noncomputable def polynomialSign {n : ℕ} (p : RationalPolynomial n) (x : Fin n → ℝ) :
    SignType :=
  SignType.sign (MvPolynomial.aeval x p)

/-- All the listed polynomial signs are constant on the set. -/
def SignInvariantOn {n : ℕ} (family : Finset (RationalPolynomial n))
    (s : Set (Fin n → ℝ)) : Prop :=
  ∀ p ∈ family, ∀ x ∈ s, ∀ y ∈ s, polynomialSign p x = polynomialSign p y

/-- Sign invariance of every top-level cell. -/
def SignInvariant {n : ℕ} (family : Finset (RationalPolynomial n))
    (decomposition : CylindricalDecomposition n) : Prop :=
  ∀ cell ∈ decomposition.1, SignInvariantOn family cell.carrier

/-- The family together with all its nonzero iterated derivatives in the last variable. -/
noncomputable def derivativeClosure {n : ℕ} (family : Finset (RationalPolynomial (n + 1))) :
    Finset (RationalPolynomial (n + 1)) :=
  family ∪ family.biUnion fun f =>
    let e := VariableBlocks.lastVariableValue ℚ n
    let p := e f
    (((Finset.range (p.natDegree + 1)).image fun j =>
      (Polynomial.derivative : Polynomial (RationalPolynomial n) →
        Polynomial (RationalPolynomial n))^[j] p).erase 0).image e.symm

/-- Keep coefficients of powers from zero through `d`, including degree `d` itself. -/
noncomputable def truncateAt {R : Type*} [Semiring R] (p : Polynomial R) (d : ℕ) : Polynomial R :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (p.coeff i)

/-- The fixed-size matrix of `(A,B) ↦ A q + B q'` with `q = truncateAt p d`.
The Mathlib Sylvester convention places the `B` columns first. -/
noncomputable def sylvesterAtDegree {R : Type*} [CommSemiring R] (p : Polynomial R) (d : ℕ) :
    Matrix (Fin (d + (d - 1))) (Fin (d + (d - 1))) R :=
  let q := truncateAt p d
  q.sylvester q.derivative d (d - 1)

/-- The determinant of the submatrix with the selected rows and columns
in increasing order. -/
def matrixMinor {R : Type*} [CommRing R] {m r : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (rows cols : Finset (Fin m)) (hr : rows.card = r) (hc : cols.card = r) : R :=
  (A.submatrix (rows.orderEmbOfFin hr) (cols.orderEmbOfFin hc)).det

/-- All square minors of positive order, with rows and columns chosen independently. -/
def matrixMinors {R : Type*} [CommRing R] [DecidableEq R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : Finset R :=
  (Finset.Icc 1 m).biUnion fun r =>
    let selections := (Finset.univ : Finset (Fin m)).powersetCard r
    selections.attach.biUnion fun rows =>
      selections.attach.image fun cols =>
        matrixMinor A rows.val cols.val (Finset.mem_powersetCard.mp rows.property).2
          (Finset.mem_powersetCard.mp cols.property).2

/-- The coefficients (including the constant coefficient) and the minors for
every positive truncation degree up to the symbolic last-variable degree.
A zero product contributes just the zero coefficient. -/
noncomputable def productProjection {n : ℕ} (product : RationalPolynomial (n + 1)) :
    Finset (RationalPolynomial n) :=
  let p := VariableBlocks.lastVariableValue ℚ n product
  ((Finset.range (p.natDegree + 1)).image p.coeff) ∪
    (Finset.Icc 1 p.natDegree).biUnion fun d => matrixMinors (sylvesterAtDegree p d)

/-- Full product-minor projection of the derivative-closed family. -/
noncomputable def project {n : ℕ} (family : Finset (RationalPolynomial (n + 1))) :
    Finset (RationalPolynomial n) :=
  ((derivativeClosure family).powerset.erase ∅).biUnion fun subfamily =>
    productProjection (∏ p ∈ subfamily, p)

/-- The polynomial and rational endpoints proposed for a coordinate.
The fields of the accepted algebraic code are checked by `Denotes`. -/
structure CoordinateCode where
  polynomial : Polynomial ℚ
  lower : ℚ
  upper : ℚ

/-- Use the common algebraic-code denotation, including validity of the proposed code. -/
def CoordinateCode.Denotes (raw : CoordinateCode) (x : RealAlgebraic) : Prop :=
  ∃ c : AlgebraicCode, c.polynomial = raw.polynomial ∧ c.lower = raw.lower ∧
    c.upper = raw.upper ∧ JointGeometry.Specs.Denotes c x

/-- A sample has one code per coordinate at its level and a finite list of proposed
polynomial signs. The optional Boolean is for truth labels in quantifier elimination. -/
structure Sample (n : ℕ) where
  coordinates : Fin n → CoordinateCode
  signs : List (RationalPolynomial n × SignType)
  truth : Option Bool

def Sample.Denotes {n : ℕ} (sample : Sample n) (x : Fin n → RealAlgebraic) : Prop :=
  ∀ i, (sample.coordinates i).Denotes (x i)

/-- A child extends its parent when its first coordinates denote the parent's
coordinates. Codes for the same coordinate may use different isolators. -/
def Sample.Extends {n : ℕ} (child : Sample (n + 1)) (parent : Sample n) : Prop :=
  ∃ x : Fin (n + 1) → RealAlgebraic, child.Denotes x ∧ parent.Denotes (Fin.init x)

/-- Interpretation of a record as a sample of a geometric cell. -/
def Sample.LiesIn {n : ℕ} (sample : Sample n) (cell : Cell n) : Prop :=
  ∃ x : Fin n → RealAlgebraic, sample.Denotes x ∧ (fun i => (x i : ℝ)) ∈ cell.carrier

/-- Section indices are on the left and sector indices on the right, both
starting at zero. The indices are checked against the number of sections. -/
abbrev StackIndex := ℕ ⊕ ℕ

mutual
  /-- The finite tree of proposed samples. A branch declares its number of sections
  and supplies indexed children one dimension above it. The root has type
  `SampleTree 0`. -/
  inductive SampleTree : ℕ → Type
    | leaf {n : ℕ} (sample : Sample n) : SampleTree n
    | branch {n : ℕ} (sample : Sample n) (sectionCount : ℕ)
        (children : SampleChildren (n + 1)) : SampleTree n

  /-- A finite list of children and their proposed stack indices. -/
  inductive SampleChildren : ℕ → Type
    | nil {n : ℕ} : SampleChildren n
    | cons {n : ℕ} (index : StackIndex) (child : SampleTree n)
        (rest : SampleChildren n) : SampleChildren n
end

universe u

def rationalPolynomialType :=
  ℕ → Type

def cellType :=
  ℕ → Type

def stackType :=
  ∀ {n : ℕ}, Cell n → Type

def cylindricalDecompositionType :=
  ℕ → Type

def polynomialSignType :=
  ∀ {n : ℕ}, RationalPolynomial n → (Fin n → ℝ) → SignType

def signInvariantOnType :=
  ∀ {n : ℕ}, Finset (RationalPolynomial n) → Set (Fin n → ℝ) → Prop

def signInvariantType :=
  ∀ {n : ℕ}, Finset (RationalPolynomial n) → CylindricalDecomposition n → Prop

def derivativeClosureType :=
  ∀ {n : ℕ}, Finset (RationalPolynomial (n + 1)) → Finset (RationalPolynomial (n + 1))

def truncateAtType :=
  ∀ {R : Type u} [Semiring R], Polynomial R → ℕ → Polynomial R

def sylvesterAtDegreeType :=
  ∀ {R : Type u} [CommSemiring R], Polynomial R →
    ∀ d : ℕ, Matrix (Fin (d + (d - 1))) (Fin (d + (d - 1))) R

def matrixMinorType :=
  ∀ {R : Type u} [CommRing R] {m r : ℕ}, Matrix (Fin m) (Fin m) R →
    ∀ rows cols : Finset (Fin m), rows.card = r → cols.card = r → R

def matrixMinorsType :=
  ∀ {R : Type u} [CommRing R] [DecidableEq R] {m : ℕ},
    Matrix (Fin m) (Fin m) R → Finset R

def productProjectionType :=
  ∀ {n : ℕ}, RationalPolynomial (n + 1) → Finset (RationalPolynomial n)

def projectType :=
  ∀ {n : ℕ}, Finset (RationalPolynomial (n + 1)) → Finset (RationalPolynomial n)

def coordinateCodeType :=
  Type

def coordinateCodeDenotesType :=
  CoordinateCode → RealAlgebraic → Prop

def sampleType :=
  ℕ → Type

def sampleDenotesType :=
  ∀ {n : ℕ}, Sample n → (Fin n → RealAlgebraic) → Prop

def sampleExtendsType :=
  ∀ {n : ℕ}, Sample (n + 1) → Sample n → Prop

def sampleLiesInType :=
  ∀ {n : ℕ}, Sample n → Cell n → Prop

def stackIndexType :=
  Type

def sampleTreeType :=
  ℕ → Type

def sampleChildrenType :=
  ℕ → Type

abbrev coordinateCodeValue : coordinateCodeType := CoordinateCode
abbrev sampleValue : sampleType := Sample
abbrev sampleTreeValue : sampleTreeType := SampleTree
abbrev sampleChildrenValue : sampleChildrenType := SampleChildren

/-- The finite bound in `derivativeClosure` omits only zero derivatives. -/
def memDerivativeClosureStatement : Prop :=
  ∀ {n : ℕ} (family : Finset (RationalPolynomial (n + 1)))
    (q : RationalPolynomial (n + 1)),
    q ∈ derivativeClosure family ↔ q ∈ family ∨
      q ≠ 0 ∧ ∃ f ∈ family, ∃ j : ℕ,
        VariableBlocks.lastVariableValue ℚ n q =
          (Polynomial.derivative : Polynomial (RationalPolynomial n) →
            Polynomial (RationalPolynomial n))^[j]
              (VariableBlocks.lastVariableValue ℚ n f)

end JointGeometry.Specs.CAD
