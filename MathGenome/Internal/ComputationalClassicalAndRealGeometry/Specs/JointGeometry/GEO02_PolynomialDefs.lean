import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Computability.PartrecCode
import Mathlib.Order.Fin.Tuple

/-! Shared coefficient and storage interfaces for GEO-02. -/

namespace JointGeometry

universe u v

/-- Decode a finite program's output after a bounded evaluation. -/
def runCodeAt {A : Type u} {B : Type v} [Primcodable A] [Primcodable B]
    (program : Nat.Partrec.Code) (fuel : ℕ) (input : A) : Option B :=
  (program.evaln fuel (Encodable.encode input)).bind Encodable.decode

/-- A finite program that terminates and returns an exact result on its specified domain. -/
structure Realizer (A : Type u) (B : Type v) [Primcodable A] [Primcodable B]
    (pre : A → Prop) (post : A → B → Prop) where
  program : Nat.Partrec.Code
  terminates : ∀ a, pre a → ∃ (fuel : ℕ) (b : B), runCodeAt program fuel a = some b
  correct : ∀ a, pre a → ∀ fuel b, runCodeAt program fuel a = some b → post a b

set_option linter.checkUnivs false in
/-- Execute an algorithm on an input satisfying its precondition. The proof of termination
justifies searching for a successful finite evaluation. -/
def Realizer.run {A : Type u} {B : Type v} [Primcodable A] [Primcodable B]
    {pre : A → Prop} {post : A → B → Prop} (r : Realizer A B pre post) (a : A)
    (ha : pre a) : {b : B // post a b} :=
  let evaluate : ℕ → Option B := fun fuel => runCodeAt r.program fuel a
  have existsFuel : ∃ fuel, (evaluate fuel).isSome := by
    obtain ⟨fuel, b, hb⟩ := r.terminates a ha
    exact ⟨fuel, by simp [evaluate, hb]⟩
  let fuel := Nat.find existsFuel
  have outputExists : (evaluate fuel).isSome := Nat.find_spec existsFuel
  let b := (evaluate fuel).get outputExists
  ⟨b, r.correct a ha fuel b (Option.some_get outputExists).symm⟩

/-- Natural numbers serve as finite codes. The interpretation can be partial and
several codes can denote the same scalar. -/
structure ScalarCoding (R : Type u) where
  decode : ℕ → Option R
  covers : ∀ r, ∃ c, decode c = some r

namespace ScalarCoding

def Valid {R : Type u} (C : ScalarCoding R) (c : ℕ) : Prop :=
  ∃ r, C.decode c = some r

/-- Value used in denotations. Storage validity excludes malformed codes. -/
def value {R : Type u} [Zero R] (C : ScalarCoding R) (c : ℕ) : R :=
  (C.decode c).getD 0

end ScalarCoding

/-- Effective commutative ring arithmetic. Binary operations take an ordered pair of codes. -/
structure EffectiveRing (R : Type u) [CommRing R] extends ScalarCoding R where
  zeroCode : ℕ
  oneCode : ℕ
  zero_correct : toScalarCoding.decode zeroCode = some 0
  one_correct : toScalarCoding.decode oneCode = some 1
  equal : Realizer (ℕ × ℕ) Bool
    (fun p => toScalarCoding.Valid p.1 ∧ toScalarCoding.Valid p.2)
    (fun p b => (b = true ↔ toScalarCoding.value p.1 = toScalarCoding.value p.2))
  add : Realizer (ℕ × ℕ) ℕ
    (fun p => toScalarCoding.Valid p.1 ∧ toScalarCoding.Valid p.2)
    (fun p c => toScalarCoding.decode c =
      some (toScalarCoding.value p.1 + toScalarCoding.value p.2))
  neg : Realizer ℕ ℕ toScalarCoding.Valid
    (fun a c => toScalarCoding.decode c = some (-toScalarCoding.value a))
  mul : Realizer (ℕ × ℕ) ℕ
    (fun p => toScalarCoding.Valid p.1 ∧ toScalarCoding.Valid p.2)
    (fun p c => toScalarCoding.decode c =
      some (toScalarCoding.value p.1 * toScalarCoding.value p.2))

structure EffectiveField (K : Type u) [Field K] extends EffectiveRing K where
  inv : Realizer ℕ ℕ
    (fun a => toEffectiveRing.toScalarCoding.Valid a ∧
      toEffectiveRing.toScalarCoding.value a ≠ 0)
    (fun a c => toEffectiveRing.toScalarCoding.decode c =
      some (toEffectiveRing.toScalarCoding.value a)⁻¹)

/-- Extra capability for algorithms that assume an effective order. -/
structure EffectiveOrder {R : Type u} [CommRing R] [LinearOrder R]
    (E : EffectiveRing R) where
  less : Realizer (ℕ × ℕ) Bool
    (fun p => E.toScalarCoding.Valid p.1 ∧ E.toScalarCoding.Valid p.2)
    (fun p b => (b = true ↔ E.toScalarCoding.value p.1 < E.toScalarCoding.value p.2))

/-- The input pair to exact division is (dividend, divisor). -/
structure EffectiveExactDivision {R : Type u} [CommRing R] (E : EffectiveRing R) where
  quotient : Realizer (ℕ × ℕ) ℕ
    (fun p => E.toScalarCoding.Valid p.1 ∧ E.toScalarCoding.Valid p.2 ∧
      E.toScalarCoding.value p.2 ≠ 0 ∧ E.toScalarCoding.value p.2 ∣ E.toScalarCoding.value p.1)
    (fun p c => E.toScalarCoding.Valid c ∧
      E.toScalarCoding.value p.2 * E.toScalarCoding.value c = E.toScalarCoding.value p.1)

/-- Optional finite enumeration of represented values. -/
structure ScalarEnumeration {R : Type u} (C : ScalarCoding R) where
  codes : List ℕ
  valid : ∀ c ∈ codes, C.Valid c
  covers : ∀ r, ∃ c ∈ codes, C.decode c = some r

/-- A finite exponent vector stores one natural number per variable. -/
abbrev Exponent (n : ℕ) := Fin n → ℕ

noncomputable def Exponent.toFinsupp {n : ℕ} : Exponent n ≃ (Fin n →₀ ℕ) :=
  Finsupp.equivFunOnFinite.symm

/-- The strict storage comparison is total. It need not satisfy any monomial-order laws. -/
structure StorageOrder (n : ℕ) where
  less : Exponent n → Exponent n → Bool
  computable : Computable₂ less
  irrefl : ∀ a, less a a = false
  trans : ∀ {a b c}, less a b = true → less b c = true → less a c = true
  total : ∀ {a b}, a ≠ b → less a b = true ∨ less b a = true

abbrev SparseStorage (n : ℕ) := List (Exponent n × ℕ)

def SparseStorage.Valid {R : Type u} [CommRing R] {n : ℕ} (C : ScalarCoding R)
    (order : StorageOrder n) (entries : SparseStorage n) : Prop :=
  entries.Pairwise (fun a b => order.less a.1 b.1 = true) ∧
    ∀ e ∈ entries, C.Valid e.2 ∧ C.value e.2 ≠ 0

noncomputable def SparseStorage.denote {R : Type u} [CommRing R] {n : ℕ}
    (C : ScalarCoding R) (entries : SparseStorage n) : MvPolynomial (Fin n) R :=
  (entries.map fun e => MvPolynomial.monomial (Exponent.toFinsupp e.1) (C.value e.2)).sum

/-- Univariate denotation through the one-variable polynomial equivalence. -/
noncomputable def SparseStorage.denoteUnivariate {R : Type u} [CommRing R]
    (C : ScalarCoding R) (entries : SparseStorage 1) : Polynomial R :=
  MvPolynomial.uniqueAlgEquiv R (Fin 1) (entries.denote C)

/-- Coefficient-level equality of sparse lists. -/
def SparseStorage.Equivalent {R : Type u} [CommRing R] {n : ℕ} (C : ScalarCoding R)
    (a b : SparseStorage n) : Prop :=
  a.map (fun e => (e.1, C.value e.2)) = b.map (fun e => (e.1, C.value e.2))

/-- Enumerate the box anchored at zero in ascending lexicographic order,
with the first coordinate varying slowest. The box in dimension zero has one entry. -/
def boxExponents : {n : ℕ} → Exponent n → List (Exponent n)
  | 0, _ => [Fin.elim0]
  | _ + 1, bound =>
      (List.range (bound 0 + 1)).flatMap fun a =>
        (boxExponents (Fin.tail bound)).map (Fin.cons a)

/-- The absent value is the distinguished empty storage for zero.
A nonempty record stores bounds and a flat coefficient array in box enumeration order. -/
abbrev DenseStorage (n : ℕ) := Option (Exponent n × List ℕ)

def DenseStorage.Valid {R : Type u} [CommRing R] {n : ℕ} (C : ScalarCoding R) :
    DenseStorage n → Prop
  | none => True
  | some (bound, codes) =>
      codes.length = (boxExponents bound).length ∧
        (∀ c ∈ codes, C.Valid c) ∧
        (∃ c ∈ codes, C.value c ≠ 0) ∧
        ∀ i, ∃ e ∈ (boxExponents bound).zip codes, e.1 i = bound i ∧ C.value e.2 ≠ 0

noncomputable def DenseStorage.denote {R : Type u} [CommRing R] {n : ℕ}
    (C : ScalarCoding R) : DenseStorage n → MvPolynomial (Fin n) R
  | none => 0
  | some (bound, codes) => SparseStorage.denote C ((boxExponents bound).zip codes)

noncomputable def DenseStorage.denoteUnivariate {R : Type u} [CommRing R]
    (C : ScalarCoding R) (storage : DenseStorage 1) : Polynomial R :=
  MvPolynomial.uniqueAlgEquiv R (Fin 1) (storage.denote C)

def DenseStorage.Equivalent {R : Type u} [CommRing R] {n : ℕ} (C : ScalarCoding R)
    (a b : DenseStorage n) : Prop :=
  a.map (fun e => (e.1, e.2.map C.value)) = b.map (fun e => (e.1, e.2.map C.value))

end JointGeometry

namespace Specs.GEO02.PolynomialDefs

open JointGeometry

universe u v

set_option linter.checkUnivs false in
def runCodeAtType := ∀ {A : Type u} {B : Type v} [Primcodable A] [Primcodable B],
    Nat.Partrec.Code → ℕ → A → Option B
set_option linter.checkUnivs false in
def realizerType := ∀ (A : Type u) (B : Type v) [Primcodable A] [Primcodable B],
    (A → Prop) → (A → B → Prop) → Type
set_option linter.checkUnivs false in
def realizerRunType := ∀ {A : Type u} {B : Type v} [Primcodable A] [Primcodable B]
    {pre : A → Prop} {post : A → B → Prop} (_r : Realizer A B pre post) (a : A),
    pre a → {b : B // post a b}
def scalarCodingType := Type u → Type u
def scalarValidType := ∀ {R : Type u}, ScalarCoding R → ℕ → Prop
def scalarValueType := ∀ {R : Type u} [Zero R], ScalarCoding R → ℕ → R
def effectiveRingType := ∀ (R : Type u) [CommRing R], Type u
def effectiveFieldType := ∀ (K : Type u) [Field K], Type u
def effectiveOrderType := ∀ {R : Type u} [CommRing R] [LinearOrder R], EffectiveRing R → Type
def effectiveExactDivisionType := ∀ {R : Type u} [CommRing R], EffectiveRing R → Type
def scalarEnumerationType := ∀ {R : Type u}, ScalarCoding R → Type
def exponentType := ℕ → Type
def toFinsuppType := ∀ {n : ℕ}, Exponent n ≃ (Fin n →₀ ℕ)
def storageOrderType := ℕ → Type
def sparseStorageType := ℕ → Type
def sparseValidType := ∀ {R : Type u} [CommRing R] {n : ℕ},
    ScalarCoding R → StorageOrder n → SparseStorage n → Prop
def sparseDenoteType := ∀ {R : Type u} [CommRing R] {n : ℕ},
    ScalarCoding R → SparseStorage n → MvPolynomial (Fin n) R
def sparseUnivariateType := ∀ {R : Type u} [CommRing R],
    ScalarCoding R → SparseStorage 1 → Polynomial R
def sparseEquivalentType := ∀ {R : Type u} [CommRing R] {n : ℕ},
    ScalarCoding R → SparseStorage n → SparseStorage n → Prop
def boxExponentsType := ∀ {n : ℕ}, Exponent n → List (Exponent n)
def denseStorageType := ℕ → Type
def denseValidType := ∀ {R : Type u} [CommRing R] {n : ℕ},
    ScalarCoding R → DenseStorage n → Prop
def denseDenoteType := ∀ {R : Type u} [CommRing R] {n : ℕ},
    ScalarCoding R → DenseStorage n → MvPolynomial (Fin n) R
def denseUnivariateType := ∀ {R : Type u} [CommRing R],
    ScalarCoding R → DenseStorage 1 → Polynomial R
def denseEquivalentType := ∀ {R : Type u} [CommRing R] {n : ℕ},
    ScalarCoding R → DenseStorage n → DenseStorage n → Prop

abbrev realizerValue : realizerType := @JointGeometry.Realizer
abbrev scalarCodingValue : scalarCodingType := @JointGeometry.ScalarCoding
abbrev effectiveRingValue : effectiveRingType := @JointGeometry.EffectiveRing
abbrev effectiveFieldValue : effectiveFieldType := @JointGeometry.EffectiveField
abbrev effectiveOrderValue : effectiveOrderType := @JointGeometry.EffectiveOrder
abbrev effectiveExactDivisionValue : effectiveExactDivisionType := @JointGeometry.EffectiveExactDivision
abbrev scalarEnumerationValue : scalarEnumerationType := @JointGeometry.ScalarEnumeration
abbrev storageOrderValue : storageOrderType := @JointGeometry.StorageOrder

def boxMembership : Prop :=
  ∀ {n : ℕ} (bound e : Exponent n), e ∈ boxExponents bound ↔ ∀ i, e i ≤ bound i

def boxLexicographic : Prop :=
  ∀ {n : ℕ} (bound : Exponent n),
    (boxExponents bound).Pairwise fun a b => (toLex a : Lex (Exponent n)) < toLex b

set_option linter.checkUnivs false in
def realizerOfPartrec : Prop :=
  ∀ {A : Type u} {B : Type v} [Primcodable A] [Primcodable B]
    {pre : A → Prop} {post : A → B → Prop} {f : A →. B},
    Partrec f →
    (∀ a, pre a → ∃ b, b ∈ f a) →
    (∀ a, pre a → ∀ b ∈ f a, post a b) →
    Nonempty (Realizer A B pre post)

end Specs.GEO02.PolynomialDefs
