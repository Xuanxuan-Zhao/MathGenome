import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_RootIsolation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SquareFreeLoop

namespace Specs.JointGeometry.GEO02_C05_06_Compare

open _root_.JointGeometry
open _root_.JointGeometry.Specs (AlgebraicCode Denotes RealAlgebraic IsolatesRoot
  IsCompleteIsolation)
open Specs.GEO02.EffectiveIndex
open Specs.GEO02.UnitDivision (storage addEntries mulEntries)
open Specs.GEO02.Arithmetic (natDegree isZero)
open Specs.GEO02.Xgcd (xgcd)
open Specs.GEO02.SquareFreeLoop (derivativeEntries)
open Specs.JointGeometry.GEO02_RootIsolation (Interval acceptsInterval acceptsList
  candidate firstAccepted)
open Polynomial

noncomputable abbrev rationalEmbedding : ℚ →+* ℝ := Rat.castHom ℝ
noncomputable abbrev rationalSubfield : Subfield ℝ := rationalEmbedding.fieldRange

structure RationalContext (K : Type) [Field K] [LinearOrder K] where
  field : EffectiveField K
  order : EffectiveOrder field.toEffectiveRing
  storageOrder : StorageOrder 1

variable {K : Type} [Field K] [LinearOrder K]

abbrev Entries (C : RationalContext K) := CodedPolynomial C.field

noncomputable def rationalPolynomial (C : RationalContext rationalSubfield) (p : Entries C) : ℚ[X] :=
  (polynomial C.field p).map rationalEmbedding.rangeRestrictFieldEquiv.symm.toRingHom

structure RawCode (C : RationalContext K) where
  entries : Entries C
  interval : Interval

def CodeValid (C : RationalContext rationalSubfield) (c : RawCode C) : Prop :=
  Valid C.field C.storageOrder c.entries ∧
  Squarefree (rationalPolynomial C c.entries) ∧
  0 < (rationalPolynomial C c.entries).natDegree ∧
  IsolatesRoot (realPolynomial C.field c.entries) c.interval.1 c.interval.2

def Represents (C : RationalContext rationalSubfield) (c : RawCode C) (x : RealAlgebraic) : Prop :=
  (c.interval.1 : ℝ) < (x : ℝ) ∧ (x : ℝ) < (c.interval.2 : ℝ) ∧
    (realPolynomial C.field c.entries).eval (x : ℝ) = 0

def squareFreePart (C : RationalContext K) (p : Entries C) : Entries C :=
  (xgcd C.field C.storageOrder p (derivativeEntries C.field C.storageOrder p)).leftQuotient

def acceptsStorage (C : RationalContext K) (p : Entries C) : Bool :=
  decide (p.Pairwise fun a b => C.storageOrder.less a.1 b.1 = true) &&
    p.all (fun a => !(isZero C.field.toEffectiveRing a.2))

def acceptsCode (C : RationalContext K) (c : RawCode C) : Bool :=
  acceptsStorage C c.entries &&
  decide (0 < natDegree (storage c.entries)) &&
  decide ((xgcd C.field C.storageOrder c.entries
    (derivativeEntries C.field C.storageOrder c.entries)).gcd.isEmpty = false) &&
  decide (natDegree (storage (xgcd C.field C.storageOrder c.entries
    (derivativeEntries C.field C.storageOrder c.entries)).gcd) = 0) &&
  acceptsInterval C.field C.order C.storageOrder c.entries c.interval

def rationalConstant (C : RationalContext K) (q : ℚ) : RawCode C :=
  let E := C.field
  ⟨addEntries E.toEffectiveRing C.storageOrder (monomialCode E 1 (oneCode E))
    (monomialCode E 0 (Specs.JointGeometry.GEO02_RootIsolation.rationalCode E (-q))),
    (q - 1, q + 1)⟩

def isolateTest (C : RationalContext K) (p : Entries C) : List Interval → Bool :=
  acceptsList C.field C.order C.storageOrder (squareFreePart C p)

def isolateCodes (C : RationalContext K) (p : Entries C)
    (h : ∃ n, (candidate (isolateTest C p) n).isSome) : List (RawCode C) :=
  (firstAccepted (isolateTest C p) h).map (RawCode.mk (squareFreePart C p))

def product (C : RationalContext K) (c d : RawCode C) : Entries C :=
  mulEntries C.field.toEffectiveRing C.storageOrder c.entries d.entries

def inside (I J : Interval) : Bool :=
  decide (I.1 < J.1 ∧ J.2 < I.2)

/-- The candidate consists of a product isolator and a bracket strictly inside
both the input bracket and that product isolator. -/
def locateTest (C : RationalContext K) (c : RawCode C) (L : List Interval)
    (IJ : Interval × Interval) : Bool :=
  L.contains IJ.1 && inside c.interval IJ.2 && inside IJ.1 IJ.2 &&
    acceptsInterval C.field C.order C.storageOrder c.entries IJ.2

def locate (C : RationalContext K) (c : RawCode C) (L : List Interval)
    (h : ∃ n, (candidate (locateTest C c L) n).isSome) : Interval :=
  (firstAccepted (locateTest C c L) h).1

def compareCodes (C : RationalContext K) (c d : RawCode C)
    (h : ∃ n, (candidate (isolateTest C (product C c d)) n).isSome)
    (hc : ∃ n, (candidate (locateTest C c (firstAccepted (isolateTest C (product C c d)) h)) n).isSome)
    (hd : ∃ n, (candidate (locateTest C d (firstAccepted (isolateTest C (product C c d)) h)) n).isSome) :
    Ordering :=
  let L := firstAccepted (isolateTest C (product C c d)) h
  compare (locate C c L hc).1 (locate C d L hd).1

def RationalContextExists : Prop := Nonempty (RationalContext rationalSubfield)

def InputCoverage : Prop :=
  ∀ (C : RationalContext rationalSubfield) (p : Polynomial ℚ),
    ∃ s : Entries C, Valid C.field C.storageOrder s ∧ rationalPolynomial C s = p

def SquareFreeExact : Prop :=
  ∀ (C : RationalContext rationalSubfield) (p : Entries C), Valid C.field C.storageOrder p →
    polynomial C.field p ≠ 0 →
    let s := squareFreePart C p
    Valid C.field C.storageOrder s ∧ Squarefree (rationalPolynomial C s) ∧
    ∀ x : ℝ, (realPolynomial C.field s).eval x = 0 ↔ (realPolynomial C.field p).eval x = 0

def ValidationExact : Prop :=
  ∀ (C : RationalContext rationalSubfield) (c : RawCode C), acceptsCode C c = true ↔ CodeValid C c

def ToAlgebraicCode : Prop :=
  ∀ (C : RationalContext rationalSubfield) (c : RawCode C), CodeValid C c →
    ∃ a : AlgebraicCode, a.polynomial = rationalPolynomial C c.entries ∧
      (a.lower, a.upper) = c.interval ∧ ∀ x, Denotes a x ↔ Represents C c x

def FromAlgebraicCode : Prop :=
  ∀ (C : RationalContext rationalSubfield) (a : AlgebraicCode),
    ∃ c : RawCode C, CodeValid C c ∧ rationalPolynomial C c.entries = a.polynomial ∧
      c.interval = (a.lower, a.upper) ∧ ∀ x, Represents C c x ↔ Denotes a x

def ConstantsExact : Prop :=
  ∀ (C : RationalContext rationalSubfield) (q : ℚ), CodeValid C (rationalConstant C q) ∧
    ∀ x : RealAlgebraic, Represents C (rationalConstant C q) x ↔ (x : ℝ) = (q : ℝ)

def IsolationExact : Prop :=
  ∀ (C : RationalContext rationalSubfield) (p : Entries C), Valid C.field C.storageOrder p →
    polynomial C.field p ≠ 0 →
    ∃ h : ∃ n, (candidate (isolateTest C p) n).isSome,
      let L := isolateCodes C p h
      IsCompleteIsolation (realPolynomial C.field p) (L.map RawCode.interval) ∧
      ∀ c ∈ L, CodeValid C c

def Coverage : Prop :=
  ∀ (C : RationalContext rationalSubfield) (x : RealAlgebraic),
    ∃ c : RawCode C, CodeValid C c ∧ Represents C c x

def ComparisonExact : Prop :=
  ∀ (C : RationalContext rationalSubfield) (c d : RawCode C), CodeValid C c → CodeValid C d →
    ∃ (h : ∃ n, (candidate (isolateTest C (product C c d)) n).isSome)
      (hc : ∃ n, (candidate (locateTest C c (firstAccepted (isolateTest C (product C c d)) h)) n).isSome)
      (hd : ∃ n, (candidate (locateTest C d (firstAccepted (isolateTest C (product C c d)) h)) n).isSome),
      ∀ x y : RealAlgebraic, Represents C c x → Represents C d y →
        let o := compareCodes C c d h hc hd
        (o = .lt ↔ (x : ℝ) < (y : ℝ)) ∧ (o = .eq ↔ x = y) ∧
        (o = .gt ↔ (y : ℝ) < (x : ℝ))

end Specs.JointGeometry.GEO02_C05_06_Compare
