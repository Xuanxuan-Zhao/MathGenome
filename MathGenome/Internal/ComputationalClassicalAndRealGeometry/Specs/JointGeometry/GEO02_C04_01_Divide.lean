import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_ModuleDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PolynomialDefs

namespace Specs.JointGeometry.GEO02.ModuleDivision

open ModuleDefs

noncomputable section

variable {k : Type*} [Field k] {n r s : ℕ}

abbrev Entry (k : Type*) [Field k] (n r s : ℕ) :=
  (Fin s × Polynomial k n) ⊕ FreeModule k n r

def heads (o : TermOrder n r) (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0) :
    Fin s → Term n r :=
  fun i => leadingTerm o (G i) (hG i)

/-- Choose a divisor, or certify that the head must move to the remainder. -/
abbrev Choice (H : Fin s → Term n r) (t : Term n r) :=
  {i : Fin s // divides (H i) t} ⊕ PLift (∀ i, ¬ divides (H i) t)

def singleTerm (t : Term n r) (c : k) : FreeModule k n r :=
  fun j => if j = t.2 then MvPolynomial.monomial t.1 c else 0

def record (H : Fin s → Term n r) (t : Term n r) (c : k) (pick : Choice H t) :
    Entry k n r s :=
  match pick with
  | .inl i => .inl (i, MvPolynomial.monomial (t.1 - (H i).1) c)
  | .inr _ => .inr (singleTerm t c)

def contribution (G : Fin s → FreeModule k n r) (e : Entry k n r s) :
    FreeModule k n r :=
  match e with
  | .inl (i, q) => q • G i
  | .inr p => p

def quotients : List (Entry k n r s) → Fin s → Polynomial k n
  | [], _ => 0
  | .inl (i, q) :: es, j => (if j = i then q else 0) + quotients es j
  | .inr _ :: es, j => quotients es j

def remainder : List (Entry k n r s) → FreeModule k n r
  | [] => 0
  | .inl _ :: es => remainder es
  | .inr p :: es => p + remainder es

def Normal (H : Fin s → Term n r) (p : FreeModule k n r) : Prop :=
  ∀ t ∈ support p, ∀ i, ¬ divides (H i) t

/-- Each nonterminal step records exactly the prescribed head multiple or head move. -/
inductive Runs (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) : FreeModule k n r → List (Entry k n r s) → Prop
  | done : Runs o G hG 0 []
  | step (h : FreeModule k n r) (hh : h ≠ 0)
      (pick : Choice (heads o G hG) (leadingTerm o h hh)) (es : List (Entry k n r s)) :
      Runs o G hG (h - contribution G
        (record (heads o G hG) (leadingTerm o h hh) (leadingCoefficient o h hh) pick)) es →
      Runs o G hG h
        (record (heads o G hG) (leadingTerm o h hh) (leadingCoefficient o h hh) pick :: es)

def divisionStepType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (h : FreeModule k n r) (hh : h ≠ 0) (pick : Choice (heads o G hG) (leadingTerm o h hh)),
    let e := record (heads o G hG) (leadingTerm o h hh) (leadingCoefficient o h hh) pick
    (∀ t ∈ support (h - contribution G e), o.order.lt t (leadingTerm o h hh)) ∧
      (∀ t ∈ support (contribution G e), o.order.le t (leadingTerm o h hh))

def divisionTerminatesType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (f : FreeModule k n r),
    ∃ es, Runs o G hG f es

def divisionCorrectType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (f : FreeModule k n r) (es : List (Entry k n r s)),
    Runs o G hG f es →
      f = (∑ i, quotients es i • G i) + remainder es ∧
      Normal (heads o G hG) (remainder es) ∧
      (∀ (hf : f ≠ 0), ∀ e ∈ es, ∀ t ∈ support (contribution G e),
        o.order.le t (leadingTerm o f hf))

def divisionQuotientBoundType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (f : FreeModule k n r) (es : List (Entry k n r s)),
    Runs o G hG f es → ∀ (hf : f ≠ 0) (i : Fin s),
      (∀ t ∈ support (quotients es i • G i), o.order.le t (leadingTerm o f hf)) ∧
      (∀ a ∈ (quotients es i).support,
        o.order.le (multiplyTerm a (heads o G hG i)) (leadingTerm o f hf))

def divisionHomogeneousType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (shifts : Fin r → ℤ) (d : ℤ) (degrees : Fin s → ℤ)
    (f : FreeModule k n r) (es : List (Entry k n r s)),
    (∀ i, isHomogeneous shifts (degrees i) (G i)) → isHomogeneous shifts d f →
    Runs o G hG f es →
      (∀ e ∈ es, isHomogeneous shifts d (contribution G e)) ∧
        isHomogeneous shifts d (remainder es)


/-- One sparse polynomial code per basis position. -/
abbrev CodedVector (E : _root_.JointGeometry.EffectiveRing k)
    (storage : _root_.JointGeometry.StorageOrder n) (r : ℕ) :=
  Fin r → {p : _root_.JointGeometry.SparseStorage n //
    p.Valid E.toScalarCoding storage}

def CodedVector.denote {E : _root_.JointGeometry.EffectiveRing k}
    {storage : _root_.JointGeometry.StorageOrder n} (v : CodedVector E storage r) :
    FreeModule k n r :=
  fun j => (v j).val.denote E.toScalarCoding

/-- A coded record contains an exponent and coefficient code, with either a generator
index for a quotient monomial or a basis position for a remainder monomial. -/
abbrev CodedEntry (n r s : ℕ) :=
  (Fin s × _root_.JointGeometry.Exponent n × ℕ) ⊕
    (Fin r × _root_.JointGeometry.Exponent n × ℕ)

def CodedEntry.Valid (C : _root_.JointGeometry.ScalarCoding k) (e : CodedEntry n r s) : Prop :=
  match e with
  | .inl (_, _, c) | .inr (_, _, c) => C.Valid c

def CodedEntry.denote (C : _root_.JointGeometry.ScalarCoding k) (e : CodedEntry n r s) :
    Entry k n r s :=
  match e with
  | .inl (i, a, c) =>
    .inl (i, MvPolynomial.monomial (_root_.JointGeometry.Exponent.toFinsupp a) (C.value c))
  | .inr (i, a, c) =>
    .inr (singleTerm (_root_.JointGeometry.Exponent.toFinsupp a, i) (C.value c))

def codedDivisionTerminatesType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (E : _root_.JointGeometry.EffectiveField k) (storage : _root_.JointGeometry.StorageOrder n)
    (o : TermOrder n r) (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (hG : ∀ i, (G i).denote ≠ 0)
    (_hm : ∀ i, leadingCoefficient o (G i).denote (hG i) = 1)
    (f : CodedVector E.toEffectiveRing storage r),
    ∃ es : List (CodedEntry n r s),
      (∀ e ∈ es, e.Valid E.toEffectiveRing.toScalarCoding) ∧
      Runs o (fun i => (G i).denote) hG f.denote
        (es.map (CodedEntry.denote E.toEffectiveRing.toScalarCoding))

end

end Specs.JointGeometry.GEO02.ModuleDivision
