import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_04_Trace
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_02

namespace Specs.GEO02.D01_04

open JointGeometry JointGeometry.GEO02.Invariants
open scoped PowerSeries

universe u v

def molienIdentity : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {n : ℕ} {G : Type v} [Group G] [Fintype G]
    (A : MatrixRepresentation k n G),
    hilbertSeries A = PowerSeries.C ((Fintype.card G : k)⁻¹) *
      ∑ g : G, (↑(molienDenominator (A g)) : PowerSeries k)⁻¹

/-- The degree piece of a candidate subalgebra, inside the ambient homogeneous piece. -/
noncomputable def candidateDegree {k : Type u} [Field k] {n : ℕ}
    (B : Subalgebra k (MvPolynomial (Fin n) k)) (d : ℕ) :
    Submodule k (degreePiece k n d) :=
  B.toSubmodule.comap (degreePiece k n d).subtype

noncomputable def candidateHilbertSeries {k : Type u} [Field k] {n : ℕ}
    (B : Subalgebra k (MvPolynomial (Fin n) k)) : PowerSeries k :=
  PowerSeries.mk fun d => (Module.finrank k (candidateDegree B d) : k)

/-- A graded candidate inside the invariants is the whole invariant ring if its
Hilbert series agrees. Gradedness is closure under each homogeneous component. -/
def hilbertSeriesCheck : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {n : ℕ} {G : Type v} [Group G]
    (A : MatrixRepresentation k n G) (B : Subalgebra k (MvPolynomial (Fin n) k)),
    B ≤ fixedSubalgebra A →
    (∀ d {f}, f ∈ B → MvPolynomial.homogeneousComponent d f ∈ B) →
    candidateHilbertSeries B = hilbertSeries A →
    (∀ d, candidateDegree B d = degreeFixed A d) ∧ B = fixedSubalgebra A

end Specs.GEO02.D01_04

namespace Specs.GEO02.D01_04

open JointGeometry JointGeometry.GEO02.Invariants
open Specs.GEO02.Arithmetic (isZero negCode)
open Specs.GEO02.UnitDivision (Entries addEntries mulEntries negEntries)
open Specs.GEO02.Xgcd (Code oneEntries denote Valid)
open Specs.GEO02.RationalFunctions (FractionCode)
open scoped PowerSeries

universe u v

variable {k : Type*} [Field k] (F : EffectiveField k) (o : StorageOrder 1)

def monomialEntries (exponent : ℕ) (a : Code F) : Entries F.toEffectiveRing :=
  if isZero F.toEffectiveRing a then [] else [(fun _ => exponent, a)]

def sumEntries (xs : List (Entries F.toEffectiveRing)) : Entries F.toEffectiveRing :=
  xs.foldr (addEntries F.toEffectiveRing o) []

/-- Compute a determinant by expanding along the first row. -/
def determinantEntries :
    (n : ℕ) → (Fin n → Fin n → Entries F.toEffectiveRing) → Entries F.toEffectiveRing
  | 0, _ => oneEntries F
  | n + 1, M => sumEntries F o <| (List.finRange (n + 1)).map fun j =>
      let term := mulEntries F.toEffectiveRing o (M 0 j)
        (determinantEntries n fun i l => M i.succ (j.succAbove l))
      if Even j.val then term else negEntries F.toEffectiveRing term

/-- Compute the denominator from the codes of a single matrix in the input list. -/
def denominatorEntries {n : ℕ} {G : Type*} [Group G]
    (input : MatrixGroupInput k n G F) (s : Fin input.codes.length) :
    Entries F.toEffectiveRing :=
  determinantEntries F o n fun i j =>
    let c : Code F := ⟨input.codes.get s i j, _,
      by simpa only [Equiv.apply_symm_apply] using input.decode_correct (input.index.symm s) i j⟩
    addEntries F.toEffectiveRing o (if i = j then oneEntries F else [])
      (monomialEntries F 1 (negCode F.toEffectiveRing c))

/-- Sum reciprocals by multiplying the polynomial denominators. -/
def sumReciprocalEntries : List (Entries F.toEffectiveRing) → FractionCode F
  | [] => ([], oneEntries F)
  | q :: qs =>
    let (p, r) := sumReciprocalEntries qs
    (addEntries F.toEffectiveRing o r (mulEntries F.toEffectiveRing o q p),
      mulEntries F.toEffectiveRing o q r)

/-- The numerator and denominator of the Molien rational expression, in sparse codes. -/
def molienEntries {n : ℕ} {G : Type*} [Group G]
    (input : MatrixGroupInput k n G F) : FractionCode F :=
  let (p, q) := sumReciprocalEntries F o <|
    (List.finRange input.codes.length).map (denominatorEntries F o input)
  let m := sumEntries F o (List.replicate input.codes.length (oneEntries F))
  (p, mulEntries F.toEffectiveRing o m q)

set_option linter.checkUnivs false in
def molienEntriesType :=
  ∀ {k : Type u} [Field k] (F : EffectiveField k) (_o : StorageOrder 1)
    {n : ℕ} {G : Type v} [Group G], MatrixGroupInput k n G F → FractionCode F

def molienEntriesExact : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] (F : EffectiveField k) (o : StorageOrder 1)
    {n : ℕ} {G : Type v} [Group G] (input : MatrixGroupInput k n G F),
    let result := molienEntries F o input
    let p := denote (F := F) result.1
    let q := denote (F := F) result.2
    letI := input.fintype
    Valid (F := F) o result.1 ∧ Valid (F := F) o result.2 ∧
    q.coeff 0 = (input.codes.length : k) ∧
    IsUnit (q.coeff 0) ∧
    (↑p : PowerSeries k) * (↑q : PowerSeries k)⁻¹ = hilbertSeries input.representation

end Specs.GEO02.D01_04
