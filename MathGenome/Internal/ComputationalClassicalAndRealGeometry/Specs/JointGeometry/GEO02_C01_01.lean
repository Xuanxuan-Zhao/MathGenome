import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_01_Storage
import Mathlib.Algebra.Polynomial.Degree.Defs

namespace Specs.GEO02.Arithmetic

open JointGeometry

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

abbrev Entry (E : EffectiveRing R) (n : ℕ) := Exponent n × {c // E.toScalarCoding.Valid c}

def Entry.raw {E : EffectiveRing R} (e : Entry E n) : Exponent n × ℕ := (e.1, e.2.val)

def coded (E : EffectiveRing R) (s : SparseStorage n)
    (h : ∀ e ∈ s, E.toScalarCoding.Valid e.2) : List (Entry E n) :=
  s.attach.map fun e => (e.val.1, ⟨e.val.2, h e.val e.property⟩)

def isZero (E : EffectiveRing R) (a : {c // E.toScalarCoding.Valid c}) : Bool :=
  (E.equal.run (a.val, E.zeroCode) ⟨a.property, ⟨0, E.zero_correct⟩⟩).val

def addCode (E : EffectiveRing R) (a b : {c // E.toScalarCoding.Valid c}) :
    {c // E.toScalarCoding.Valid c} :=
  let c := E.add.run (a.val, b.val) ⟨a.property, b.property⟩
  ⟨c.val, ⟨_, c.property⟩⟩

def mulCode (E : EffectiveRing R) (a b : {c // E.toScalarCoding.Valid c}) :
    {c // E.toScalarCoding.Valid c} :=
  let c := E.mul.run (a.val, b.val) ⟨a.property, b.property⟩
  ⟨c.val, ⟨_, c.property⟩⟩

def negCode (E : EffectiveRing R) (a : {c // E.toScalarCoding.Valid c}) :
    {c // E.toScalarCoding.Valid c} :=
  let c := E.neg.run a.val a.property
  ⟨c.val, ⟨_, c.property⟩⟩

def storageLE {E : EffectiveRing R} (order : StorageOrder n) (a b : Entry E n) : Bool :=
  !order.less b.1 a.1

def consNonzero (E : EffectiveRing R) (a : Entry E n) (xs : List (Entry E n)) :
    List (Entry E n) :=
  if isZero E a.2 then xs else a :: xs

/-- Insert at the front of a normalized suffix, combining equal head exponents. -/
def normalizeStep (E : EffectiveRing R) (a : Entry E n) :
    List (Entry E n) → List (Entry E n)
  | [] => consNonzero E a []
  | b :: bs =>
      if a.1 = b.1 then consNonzero E (a.1, addCode E a.2 b.2) bs
      else consNonzero E a (b :: bs)

/-- Merge two sorted lists, then coalesce adjacent equal exponents and drop zeros. -/
def mergeAdd (E : EffectiveRing R) (order : StorageOrder n) (s t : SparseStorage n)
    (hs : s.Valid E.toScalarCoding order) (ht : t.Valid E.toScalarCoding order) :
    SparseStorage n :=
  let xs := coded E s (fun e he => (hs.2 e he).1)
  let ys := coded E t (fun e he => (ht.2 e he).1)
  ((xs.merge ys (storageLE order)).foldr (normalizeStep E) []).map Entry.raw

/-- Form every pair product, sort by the sum exponent, then normalize. -/
def convolutionMul (E : EffectiveRing R) (order : StorageOrder n) (s t : SparseStorage n)
    (hs : s.Valid E.toScalarCoding order) (ht : t.Valid E.toScalarCoding order) :
    SparseStorage n :=
  let xs := coded E s (fun e he => (hs.2 e he).1)
  let ys := coded E t (fun e he => (ht.2 e he).1)
  let products := xs.flatMap fun a => ys.map fun b =>
    (a.1 + b.1, mulCode E a.2 b.2)
  ((products.mergeSort (storageLE order)).foldr (normalizeStep E) []).map Entry.raw

def negate (E : EffectiveRing R) (order : StorageOrder n) (s : SparseStorage n)
    (hs : s.Valid E.toScalarCoding order) : SparseStorage n :=
  (coded E s (fun e he => (hs.2 e he).1)).map fun a => (a.1, (negCode E a.2).val)

def equalEntries (E : EffectiveRing R) : List (Entry E n) → List (Entry E n) → Bool
  | [], [] => true
  | a :: as, b :: bs =>
      decide (a.1 = b.1) &&
        (E.equal.run (a.2.val, b.2.val) ⟨a.2.property, b.2.property⟩).val &&
        equalEntries E as bs
  | _, _ => false

/-- Compare the sorted exponent lists and use exact scalar equality for coefficients. -/
def equal (E : EffectiveRing R) (order : StorageOrder n) (s t : SparseStorage n)
    (hs : s.Valid E.toScalarCoding order) (ht : t.Valid E.toScalarCoding order) : Bool :=
  equalEntries E (coded E s (fun e he => (hs.2 e he).1))
    (coded E t (fun e he => (ht.2 e he).1))

abbrev coefficient (E : EffectiveRing R) (a : Exponent n) (s : SparseStorage n) :=
  Storage.coefficientCode E.zeroCode a s

/-- The maximum recorded univariate exponent, with 0 for empty support. -/
def natDegree (s : SparseStorage 1) : ℕ :=
  (s.map fun e => e.1 0).foldr max 0

def degree (s : SparseStorage 1) : WithBot ℕ :=
  if s.isEmpty then ⊥ else (natDegree s : WithBot ℕ)

def leadingCoefficient (E : EffectiveRing R) (s : SparseStorage 1) : ℕ :=
  coefficient E (fun _ => natDegree s) s

def binaryType := ∀ {R : Type u} [CommRing R] {n : ℕ}
    (E : EffectiveRing R) (order : StorageOrder n) (s t : SparseStorage n),
    s.Valid E.toScalarCoding order → t.Valid E.toScalarCoding order → SparseStorage n

def negateType := ∀ {R : Type u} [CommRing R] {n : ℕ}
    (E : EffectiveRing R) (order : StorageOrder n) (s : SparseStorage n),
    s.Valid E.toScalarCoding order → SparseStorage n

def equalType := ∀ {R : Type u} [CommRing R] {n : ℕ}
    (E : EffectiveRing R) (order : StorageOrder n) (s t : SparseStorage n),
    s.Valid E.toScalarCoding order → t.Valid E.toScalarCoding order → Bool

def coefficientType := ∀ {R : Type u} [CommRing R] {n : ℕ},
    EffectiveRing R → Exponent n → SparseStorage n → ℕ

def natDegreeType := SparseStorage 1 → ℕ
def degreeType := SparseStorage 1 → WithBot ℕ
def leadingCoefficientType := ∀ {R : Type u} [CommRing R], EffectiveRing R → SparseStorage 1 → ℕ

def mergeAddExact : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (order : StorageOrder n)
    (s t : SparseStorage n) (hs : s.Valid E.toScalarCoding order) (ht : t.Valid E.toScalarCoding order),
    let r := mergeAdd E order s t hs ht
    r.Valid E.toScalarCoding order ∧
      r.denote E.toScalarCoding = s.denote E.toScalarCoding + t.denote E.toScalarCoding

def convolutionMulExact : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (order : StorageOrder n)
    (s t : SparseStorage n) (hs : s.Valid E.toScalarCoding order) (ht : t.Valid E.toScalarCoding order),
    let r := convolutionMul E order s t hs ht
    r.Valid E.toScalarCoding order ∧
      r.denote E.toScalarCoding = s.denote E.toScalarCoding * t.denote E.toScalarCoding

def negateExact : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (order : StorageOrder n)
    (s : SparseStorage n) (hs : s.Valid E.toScalarCoding order),
    let r := negate E order s hs
    r.Valid E.toScalarCoding order ∧ r.denote E.toScalarCoding = -s.denote E.toScalarCoding

def coefficientExact : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (order : StorageOrder n)
    (s : SparseStorage n) (a : Exponent n), s.Valid E.toScalarCoding order →
    E.toScalarCoding.Valid (coefficient E a s) ∧
      E.toScalarCoding.value (coefficient E a s) =
        (s.denote E.toScalarCoding).coeff (Exponent.toFinsupp a)

def equalExact : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (order : StorageOrder n)
    (s t : SparseStorage n) (hs : s.Valid E.toScalarCoding order) (ht : t.Valid E.toScalarCoding order),
    equal E order s t hs ht = true ↔ s.denote E.toScalarCoding = t.denote E.toScalarCoding

def univariateExact : Prop :=
  ∀ {R : Type u} [CommRing R] (E : EffectiveRing R) (order : StorageOrder 1)
    (s t : SparseStorage 1) (hs : s.Valid E.toScalarCoding order) (ht : t.Valid E.toScalarCoding order),
    let p := s.denoteUnivariate E.toScalarCoding
    let q := t.denoteUnivariate E.toScalarCoding
    (mergeAdd E order s t hs ht).denoteUnivariate E.toScalarCoding = p + q ∧
    (convolutionMul E order s t hs ht).denoteUnivariate E.toScalarCoding = p * q ∧
    (negate E order s hs).denoteUnivariate E.toScalarCoding = -p ∧
    (equal E order s t hs ht = true ↔ p = q) ∧
    (∀ k, E.toScalarCoding.value (coefficient E (fun _ => k) s) = p.coeff k)

def univariateDegreeExact : Prop :=
  ∀ {R : Type u} [CommRing R] (E : EffectiveRing R) (order : StorageOrder 1)
    (s : SparseStorage 1), s.Valid E.toScalarCoding order →
    let p := s.denoteUnivariate E.toScalarCoding
    natDegree s = p.natDegree ∧ degree s = p.degree ∧
    E.toScalarCoding.Valid (leadingCoefficient E s) ∧
    E.toScalarCoding.value (leadingCoefficient E s) = p.leadingCoeff

def canonicalAndArithmetic : Prop :=
  Storage.sparseCanonical.{u} ∧ Storage.denseCanonical.{u} ∧ Storage.minimalBox.{u} ∧
    Storage.sparseToDenseExact.{u} ∧ Storage.denseToSparseExact.{u} ∧ Storage.conversionsInverse.{u} ∧
    mergeAddExact.{u} ∧ convolutionMulExact.{u}

end Specs.GEO02.Arithmetic
