import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PolynomialDefs

namespace Specs.GEO02.Storage

open JointGeometry

universe u

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Coordinatewise maximum of a finite list of exponent records. -/
def boundingExponent : SparseStorage n → Exponent n
  | [] => fun _ => 0
  | e :: rest => fun i => max (e.1 i) (boundingExponent rest i)

/-- Lookup in a sparse list, using the zero code for a missing exponent. -/
def coefficientCode (zeroCode : ℕ) (a : Exponent n) : SparseStorage n → ℕ
  | [] => zeroCode
  | e :: rest => if a = e.1 then e.2 else coefficientCode zeroCode a rest

/-- Fill the lexicographically indexed box by lookup in the sparse list. -/
def sparseToDense (E : EffectiveRing R) : SparseStorage n → DenseStorage n
  | [] => none
  | e :: rest =>
      let bound := boundingExponent (e :: rest)
      some (bound, (boxExponents bound).map fun a => coefficientCode E.zeroCode a (e :: rest))

/-- Scan a box with exact zero tests, then sort the retained entries in storage order. -/
def denseToSparse (E : EffectiveRing R) (order : StorageOrder n) :
    (d : DenseStorage n) → DenseStorage.Valid E.toScalarCoding d → SparseStorage n
  | none, _ => []
  | some (bound, codes), hd =>
      let entries := (boxExponents bound).zip codes
      let support := (entries.attach.filter fun e =>
        !(E.equal.run (e.val.2, E.zeroCode)
          ⟨hd.2.1 _ (List.of_mem_zip e.property).2, ⟨0, E.zero_correct⟩⟩).val).map
            Subtype.val
      support.mergeSort fun a b => !order.less b.1 a.1

def sparseCanonical : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (order : StorageOrder n) (p : MvPolynomial (Fin n) R),
    ∃ s : SparseStorage n, s.Valid E.toScalarCoding order ∧ s.denote E.toScalarCoding = p ∧
      ∀ t : SparseStorage n, t.Valid E.toScalarCoding order → t.denote E.toScalarCoding = p →
        s.Equivalent E.toScalarCoding t

def denseCanonical : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (p : MvPolynomial (Fin n) R),
    ∃ d : DenseStorage n, d.Valid E.toScalarCoding ∧ d.denote E.toScalarCoding = p ∧
      ∀ d' : DenseStorage n, d'.Valid E.toScalarCoding → d'.denote E.toScalarCoding = p →
        d.Equivalent E.toScalarCoding d'

def minimalBox : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (bound : Exponent n) (codes : List ℕ),
    let d : DenseStorage n := some (bound, codes)
    d.Valid E.toScalarCoding →
    d.denote E.toScalarCoding ≠ 0 ∧
    (∀ a ∈ (d.denote E.toScalarCoding).support, ∀ i, a i ≤ bound i) ∧
    (∀ i, ∃ a ∈ (d.denote E.toScalarCoding).support, a i = bound i) ∧
    ∀ b : Exponent n, (∀ a ∈ (d.denote E.toScalarCoding).support, ∀ i, a i ≤ b i) →
      ∀ i, bound i ≤ b i

def sparseToDenseExact : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (order : StorageOrder n) (s : SparseStorage n),
    s.Valid E.toScalarCoding order →
    let d := sparseToDense E s
    d.Valid E.toScalarCoding ∧ d.denote E.toScalarCoding = s.denote E.toScalarCoding

def denseToSparseExact : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (order : StorageOrder n) (d : DenseStorage n)
    (hd : d.Valid E.toScalarCoding),
    let s := denseToSparse E order d hd
    s.Valid E.toScalarCoding order ∧ s.denote E.toScalarCoding = d.denote E.toScalarCoding

/-- Round trips preserve the exponent data and decoded coefficient lists. -/
def conversionsInverse : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (E : EffectiveRing R) (order : StorageOrder n),
    (∀ (s : SparseStorage n), s.Valid E.toScalarCoding order →
      ∃ h : (sparseToDense E s).Valid E.toScalarCoding,
        (denseToSparse E order (sparseToDense E s) h).Equivalent E.toScalarCoding s) ∧
    ∀ (d : DenseStorage n) (hd : d.Valid E.toScalarCoding),
      (sparseToDense E (denseToSparse E order d hd)).Equivalent E.toScalarCoding d

end Specs.GEO02.Storage
