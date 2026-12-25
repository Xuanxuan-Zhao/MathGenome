import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_02_Fixed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_Xgcd
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FieldLinear
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace JointGeometry.Berlekamp

open Polynomial
open Specs.GEO02.UnitDivision Specs.GEO02.Arithmetic
open GEO02.IncrementalLinear GEO02.FieldLinear

universe u
variable {K : Type u} [Field K]

/-- Coordinates in the power basis of the monic quotient. -/
noncomputable def coordinates {f : K[X]} (hf : f.Monic) :
    Quotient f ≃ₗ[K] (Fin f.natDegree → K) :=
  (AdjoinRoot.powerBasisAux' hf).equivFun

/-- The cardinality-power matrix before subtracting the identity. -/
noncomputable def powerMatrix [Fintype K] (f : K[X]) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  fun i j => (((X : K[X]) ^ ((j : ℕ) * Fintype.card K)) %ₘ f).coeff i

variable {E : EffectiveField K}

abbrev CodedPolynomial (E : EffectiveField K) := Entries E.toEffectiveRing

def singletonTerm (E : EffectiveField K) (n : ℕ) (c : Code E) : CodedPolynomial E :=
  consNonzero E.toEffectiveRing (fun _ => n, c) []

def codedFixedMatrix [Fintype K] (E : EffectiveField K) (o : StorageOrder 1)
    (f : CodedPolynomial E) :
    CodedMatrix E (Specs.GEO02.Arithmetic.natDegree (storage f)) (Specs.GEO02.Arithmetic.natDegree (storage f)) :=
  fun j =>
    let p := singletonTerm E ((j : ℕ) * Fintype.card K) (GEO02.FieldLinear.one E)
    let r := (Specs.GEO02.Xgcd.divideEntries E o p f).2
    Vector.ofFn fun i =>
      let c := lookup E.toEffectiveRing (fun _ => (i : ℕ)) r
      if i = j then (add c (neg (GEO02.FieldLinear.one E)).1).1 else c

def relationPolynomial (E : EffectiveField K) (o : StorageOrder 1) {n : ℕ}
    (v : Vector (Code E) n) : CodedPolynomial E :=
  let terms : List (Entry E.toEffectiveRing 1) := List.ofFn fun i : Fin n =>
    (fun _ => (i : ℕ), v[i])
  ((terms.mergeSort (storageLE o)).foldr (normalizeStep E.toEffectiveRing) [])

def nonscalar {n : ℕ} (v : Vector (Code E) n) : Bool :=
  (List.finRange n).any fun i => decide (0 < (i : ℕ)) && !(testZero v[i]).1.val

def scalarEqual (a b : Code E) : Bool :=
  (E.equal.run (a.val, b.val) ⟨a.property, b.property⟩).val

/-- Keep one code per value, allowing the input enumeration to repeat values. -/
def distinctCodes : List (Code E) → List (Code E)
  | [] => []
  | a :: as =>
    let rest := distinctCodes as
    if rest.any (scalarEqual a) then rest else a :: rest

def enumCodes (S : ScalarEnumeration E.toScalarCoding) : List (Code E) :=
  distinctCodes (S.codes.attach.map fun a => ⟨a.val, S.valid a.val a.property⟩)

def codedBucket (E : EffectiveField K) (o : StorageOrder 1)
    (f u : CodedPolynomial E) (a : Code E) : CodedPolynomial E :=
  (Specs.GEO02.Xgcd.xgcd E o f
    (addEntries E.toEffectiveRing o u (singletonTerm E 0 (neg a).1))).gcd

/-- Dimension one certifies irreducibility. Otherwise use the first nonscalar
kernel relation and retain the gcds of positive degree. -/
def splitStep [Fintype K] (E : EffectiveField K) (o : StorageOrder 1)
    (S : ScalarEnumeration E.toScalarCoding) (f : CodedPolynomial E) :
    Option (CodedPolynomial E × List (CodedPolynomial E)) :=
  let a := analyze (codedFixedMatrix E o f)
  if a.nullity = 1 then none
  else
    ((List.finRange a.nullity).find? fun j => nonscalar (a.relations j)).map fun j =>
      let p := relationPolynomial E o (a.relations j)
      let pieces := (enumCodes S).map (codedBucket E o f p)
      (p, pieces.filter fun g => decide (0 < Specs.GEO02.Arithmetic.natDegree (storage g)))

end JointGeometry.Berlekamp

namespace Specs.JointGeometry.Berlekamp.Split

open Polynomial _root_.JointGeometry _root_.JointGeometry.Berlekamp
open _root_.JointGeometry.GEO02.FieldLinear
open Specs.GEO02.UnitDivision Specs.GEO02.Xgcd

universe u

def splitStepType :=
  ∀ {K : Type u} [Field K] [Fintype K] (E : EffectiveField K), StorageOrder 1 →
    ScalarEnumeration E.toScalarCoding → CodedPolynomial E →
    Option (CodedPolynomial E × List (CodedPolynomial E))

def powerMatrixExact : Prop :=
  ∀ {K : Type u} [Field K] [Fintype K] {f : K[X]} (hf : f.Monic) (x : Quotient f),
    (powerMatrix f).mulVecLin (coordinates hf x) = coordinates hf (qPower f x)

def codedFixedMatrixExact : Prop :=
  ∀ {K : Type u} [Field K] [Fintype K] (E : EffectiveField K) (o : StorageOrder 1)
    (f : CodedPolynomial E), Valid (F := E) o f → (denote (F := E) f).Monic →
    ∀ i j : Fin (Specs.GEO02.Arithmetic.natDegree (storage f)),
      matrix (codedFixedMatrix E o f) i j =
        (((X : K[X]) ^ ((j : ℕ) * Fintype.card K)) %ₘ (denote (F := E) f)).coeff i -
          (if i = j then 1 else 0)

def splitStepExact : Prop :=
  ∀ {K : Type u} [Field K] [Fintype K] (E : EffectiveField K) (o : StorageOrder 1)
    (S : ScalarEnumeration E.toScalarCoding) (s : CodedPolynomial E),
    Valid (F := E) o s →
    let f := denote (F := E) s
    f.Monic → Squarefree f → 0 < f.natDegree →
    match splitStep E o S s with
    | none => Irreducible f ∧ Module.finrank K (fixedSpace f) = 1
    | some (p, pieces) =>
      let g := denote (F := E) p
      let u : Quotient f := Ideal.Quotient.mk _ g
      let ps := pieces.map (denote (F := E))
      Valid (F := E) o p ∧ u ∈ fixedSpace f ∧
        (∀ a : K, u ≠ algebraMap K (Quotient f) a) ∧
        (∀ t ∈ pieces, Valid (F := E) o t) ∧
        (∀ t : K[X], t ∈ ps ↔ t ≠ 1 ∧ ∃ a : K, IsMonicGcd f (g - C a) t) ∧
        ps.Pairwise IsCoprime ∧ ps.prod = f ∧ 2 ≤ ps.length ∧
        ∀ t ∈ ps, t.Monic ∧ Squarefree t ∧ 0 < t.natDegree ∧ t.natDegree < f.natDegree

end Specs.JointGeometry.Berlekamp.Split
