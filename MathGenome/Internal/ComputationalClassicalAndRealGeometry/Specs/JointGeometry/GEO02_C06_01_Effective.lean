import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_01_Sides
import Mathlib.Algebra.Field.Subfield.Basic

namespace Specs.GEO02.EffectiveIndex

open _root_.JointGeometry Polynomial
open Specs.GEO02.Arithmetic (isZero consNonzero negCode)
open Specs.GEO02.UnitDivision (Entries storage lookup addEntries mulEntries negEntries divideLoop)
open Specs.JointGeometry.GEO02_IndexDefs

section Codes

variable {F : Type*} [Field F]

abbrev Code (E : EffectiveField F) := {c // E.toScalarCoding.Valid c}
abbrev CodedPolynomial (E : EffectiveField F) := Entries E.toEffectiveRing

/-- Finite endpoints are supplied as coefficient codes. -/
inductive Endpoint (E : EffectiveField F) where
  | bot
  | finite (code : Code E)
  | top

def zeroCode (E : EffectiveField F) : Code E :=
  ⟨E.zeroCode, ⟨0, E.zero_correct⟩⟩

def oneCode (E : EffectiveField F) : Code E :=
  ⟨E.oneCode, ⟨1, E.one_correct⟩⟩

noncomputable def scalar (E : EffectiveField F) (c : Code E) : F :=
  E.toScalarCoding.value c.val

noncomputable def polynomial (E : EffectiveField F) (p : CodedPolynomial E) : F[X] :=
  (storage p).denoteUnivariate E.toScalarCoding

def Valid (E : EffectiveField F) (order : StorageOrder 1) (p : CodedPolynomial E) : Prop :=
  (storage p).Valid E.toScalarCoding order

theorem isZero_iff (E : EffectiveField F) (c : Code E) :
    isZero E.toEffectiveRing c = true ↔ scalar E c = 0 := by
  unfold isZero scalar
  simpa [ScalarCoding.value, E.zero_correct] using
    (E.equal.run (c.val, E.zeroCode) ⟨c.property, ⟨0, E.zero_correct⟩⟩).property

/-- Long division uses the inverse of the stored leading coefficient. -/
def divide (E : EffectiveField F) (order : StorageOrder 1)
    (p q : CodedPolynomial E) : CodedPolynomial E × CodedPolynomial E :=
  let n := Specs.GEO02.Arithmetic.natDegree (storage q)
  let lc := lookup E.toEffectiveRing (fun _ => n) q
  if h : isZero E.toEffectiveRing lc = true then ([], p)
  else
    let inv := E.inv.run lc.val ⟨lc.property, fun hz => h ((isZero_iff E lc).mpr hz)⟩
    divideLoop E.toEffectiveRing order ⟨inv.val, ⟨_, inv.property⟩⟩ q n
      (Specs.GEO02.Arithmetic.natDegree (storage p) + 1) p

def chainLoop (E : EffectiveField F) (order : StorageOrder 1) :
    ℕ → CodedPolynomial E → CodedPolynomial E → List (CodedPolynomial E)
  | 0, _, _ => []
  | n + 1, p, q =>
      if p.isEmpty then []
      else p :: chainLoop E order n q (negEntries E.toEffectiveRing (divide E order p q).2)

/-- The chain starts at the denominator and the first ordinary remainder. -/
def chain (E : EffectiveField F) (order : StorageOrder 1)
    (a b : CodedPolynomial E) : List (CodedPolynomial E) :=
  chainLoop E order (Specs.GEO02.Arithmetic.natDegree (storage b) + 1)
    b (divide E order a b).2

def monomialCode (E : EffectiveField F) (n : ℕ) (c : Code E) : CodedPolynomial E :=
  consNonzero E.toEffectiveRing (fun _ => n, c) []

def powEntries (E : EffectiveField F) (order : StorageOrder 1) (p : CodedPolynomial E) :
    ℕ → CodedPolynomial E
  | 0 => monomialCode E 0 (oneCode E)
  | n + 1 => mulEntries E.toEffectiveRing order (powEntries E order p n) p

/-- Substitute (Y+t) using exact storage arithmetic. -/
def shift (E : EffectiveField F) (order : StorageOrder 1) (t : Code E)
    (p : CodedPolynomial E) : CodedPolynomial E :=
  let y := addEntries E.toEffectiveRing order (monomialCode E 1 (oneCode E)) (monomialCode E 0 t)
  p.foldr (fun e acc =>
    addEntries E.toEffectiveRing order
      (mulEntries E.toEffectiveRing order (monomialCode E 0 e.2)
        (powEntries E order y (e.1 0))) acc) []

variable [LinearOrder F]

def signCode (E : EffectiveField F) (O : EffectiveOrder E.toEffectiveRing)
    (c : Code E) : SignType :=
  if isZero E.toEffectiveRing c then 0
  else if (O.less.run (c.val, E.zeroCode) ⟨c.property, (zeroCode E).property⟩).val then -1
  else 1

def pointSign (E : EffectiveField F) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (t : Code E) (p : CodedPolynomial E) : SignType :=
  signCode E O (lookup E.toEffectiveRing (fun _ => 0) (shift E order t p))

def sideSign (E : EffectiveField F) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (right : Bool) (t : Endpoint E)
    (p : CodedPolynomial E) : SignType :=
  let d := Specs.GEO02.Arithmetic.natDegree (storage p)
  let lc := lookup E.toEffectiveRing (fun _ => d) p
  match t with
  | .bot => signCode E O lc * (-1 : SignType) ^ d
  | .top => signCode E O lc
  | .finite c =>
      let q := shift E order c p
      let coeff := fun k => lookup E.toEffectiveRing (fun _ => k) q
      match (List.range (d + 1)).find? (fun k => !isZero E.toEffectiveRing (coeff k)) with
      | none => 0
      | some k => signCode E O (coeff k) * (if right then 1 else (-1 : SignType) ^ k)

def variation (E : EffectiveField F) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (right : Bool) (t : Endpoint E)
    (l : List (CodedPolynomial E)) : ℤ :=
  ((l.map (sideSign E O order right t)).signVariations : ℤ)

def DivideType := ∀ {F : Type*} [Field F] (E : EffectiveField F), StorageOrder 1 →
  CodedPolynomial E → CodedPolynomial E → CodedPolynomial E × CodedPolynomial E

def ChainType := ∀ {F : Type*} [Field F] (E : EffectiveField F), StorageOrder 1 →
  CodedPolynomial E → CodedPolynomial E → List (CodedPolynomial E)

def ShiftType := ∀ {F : Type*} [Field F] (E : EffectiveField F), StorageOrder 1 →
  Code E → CodedPolynomial E → CodedPolynomial E

def PointSignType := ∀ {F : Type*} [Field F] [LinearOrder F]
  (E : EffectiveField F), EffectiveOrder E.toEffectiveRing →
  StorageOrder 1 → Code E → CodedPolynomial E → SignType

def SideSignType := ∀ {F : Type*} [Field F] [LinearOrder F]
  (E : EffectiveField F), EffectiveOrder E.toEffectiveRing →
  StorageOrder 1 → Bool → Endpoint E → CodedPolynomial E → SignType

def VariationType := ∀ {F : Type*} [Field F] [LinearOrder F]
  (E : EffectiveField F), EffectiveOrder E.toEffectiveRing →
  StorageOrder 1 → Bool → Endpoint E → List (CodedPolynomial E) → ℤ

end Codes

section Real

variable {K : Subfield ℝ}

noncomputable def realPolynomial (E : EffectiveField K) (p : CodedPolynomial E) : ℝ[X] :=
  (polynomial E p).map K.subtype

noncomputable def realEndpoint (E : EffectiveField K) : Endpoint E → EReal
  | .bot => ⊥
  | .finite c => ((scalar E c : K) : ℝ)
  | .top => ⊤

end Real

def MapDivision : Prop :=
  ∀ (K : Subfield ℝ) (p q : K[X]), q ≠ 0 →
    (p / q).map K.subtype = p.map K.subtype / q.map K.subtype ∧
    (p % q).map K.subtype = p.map K.subtype % q.map K.subtype

def MapChain : Prop :=
  ∀ (K : Subfield ℝ) (a b : K[X]),
    (Polynomial.sturmSeq b (a % b)).map (Polynomial.map K.subtype) =
      signedRemainders (a.map K.subtype) (b.map K.subtype)

def MapEvaluation : Prop :=
  ∀ (K : Subfield ℝ) (p : K[X]) (t : K),
    (p.map K.subtype).eval (t : ℝ) = ((p.eval t : K) : ℝ) ∧
    ((p.map K.subtype).eval (t : ℝ) = 0 ↔ p.eval t = 0) ∧
    SignType.sign ((p.map K.subtype).eval (t : ℝ)) = SignType.sign (p.eval t)

def DivideExact : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (order : StorageOrder 1) (p q : CodedPolynomial E),
    Valid E order p → Valid E order q → polynomial E q ≠ 0 →
    let r := divide E order p q
    Valid E order r.1 ∧ Valid E order r.2 ∧
      polynomial E r.1 = polynomial E p / polynomial E q ∧
      polynomial E r.2 = polynomial E p % polynomial E q

def ChainExact : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (order : StorageOrder 1) (a b : CodedPolynomial E),
    Valid E order a → Valid E order b → polynomial E b ≠ 0 →
    let l := chain E order a b
    (∀ p ∈ l, Valid E order p ∧ polynomial E p ≠ 0) ∧
      l.map (realPolynomial E) = signedRemainders (realPolynomial E a) (realPolynomial E b)

def ShiftExact : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (order : StorageOrder 1)
    (t : Code E) (p : CodedPolynomial E),
    Valid E order (shift E order t p) ∧
      polynomial E (shift E order t p) = (polynomial E p).taylor (scalar E t)

def PointSignExact : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (t : Code E) (p : CodedPolynomial E),
    pointSign E O order t p = SignType.sign ((realPolynomial E p).eval ((scalar E t : K) : ℝ))

def SideSignExact : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (right : Bool) (t : Endpoint E) (p : CodedPolynomial E),
    Valid E order p → polynomial E p ≠ 0 →
    sideSign E O order right t p =
      eventualSign (realPolynomial E p) (endpointFilter right (realEndpoint E t))

def VariationExact : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (right : Bool) (t : Endpoint E) (l : List (CodedPolynomial E)),
    (∀ p ∈ l, Valid E order p ∧ polynomial E p ≠ 0) →
    variation E O order right t l = oneSidedVariation (l.map (realPolynomial E)) right (realEndpoint E t)

end Specs.GEO02.EffectiveIndex
