import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_01
import Mathlib.Algebra.Polynomial.Derivative

namespace Specs.JointGeometry.GEO02_C06_02

open Polynomial
open Specs.JointGeometry.GEO02_IndexDefs
open Specs.GEO02.EffectiveIndex
open Specs.GEO02.Arithmetic (addCode mulCode)
open Specs.GEO02.UnitDivision (addEntries mulEntries)
open _root_.JointGeometry (EffectiveField EffectiveOrder StorageOrder)

def SturmTarski : Prop :=
  ∀ (P Q : ℝ[X]) (a b : EReal), P ≠ 0 → a < b →
    tarskiQuery Q P a b = cauchyIndex (Q * P.derivative) P a b

def VariationFormula : Prop :=
  ∀ (P Q : ℝ[X]) (a b : EReal), P ≠ 0 → a < b →
    let chain := signedRemainders (Q * P.derivative) P
    tarskiQuery Q P a b =
      oneSidedVariation chain true a - oneSidedVariation chain false b

open scoped Classical in
/-- Distinct roots in the interval with the requested finite endpoints included. -/
noncomputable def intervalRoots (P : ℝ[X]) (a b : EReal) (left right : Bool) : Finset ℝ :=
  P.roots.toFinset.filter fun r =>
    (a < (r : EReal) ∨ left = true ∧ a = (r : EReal)) ∧
    ((r : EReal) < b ∨ right = true ∧ (r : EReal) = b)

open scoped Classical in
noncomputable def intervalQuery (Q P : ℝ[X]) (a b : EReal) (left right : Bool) : ℤ :=
  ∑ r ∈ intervalRoots P a b left right, (SignType.sign (Q.eval r) : ℤ)

open scoped Classical in
noncomputable def endpointContribution (Q P : ℝ[X]) (t : EReal) (included : Bool) : ℤ :=
  if included then
    EReal.rec 0 (fun r => if P.eval r = 0 then (SignType.sign (Q.eval r) : ℤ) else 0) 0 t
  else 0

def EndpointFormula : Prop :=
  ∀ (P Q : ℝ[X]) (a b : EReal) (left right : Bool), P ≠ 0 → a < b →
    intervalQuery Q P a b left right =
      tarskiQuery Q P a b + endpointContribution Q P a left + endpointContribution Q P b right

def OpenRootCount : Prop :=
  ∀ (P : ℝ[X]) (a b : EReal), P ≠ 0 → a < b →
    tarskiQuery 1 P a b = ((interiorRoots P a b).card : ℤ)

def IntervalRootCount : Prop :=
  ∀ (P : ℝ[X]) (a b : EReal) (left right : Bool), P ≠ 0 → a < b →
    intervalQuery 1 P a b left right = ((intervalRoots P a b left right).card : ℤ)

section Codes

variable {F : Type*} [Field F]

def natCode (E : EffectiveField F) : ℕ → Code E
  | 0 => zeroCode E
  | n + 1 => addCode E.toEffectiveRing (natCode E n) (oneCode E)

/-- Differentiate each stored monomial by exact coefficient arithmetic. -/
def derivativeCode (E : EffectiveField F) (order : StorageOrder 1)
    (p : CodedPolynomial E) : CodedPolynomial E :=
  p.foldr (fun e acc =>
    let n := e.1 0
    addEntries E.toEffectiveRing order
      (monomialCode E (n - 1) (mulCode E.toEffectiveRing (natCode E n) e.2)) acc) []

def DerivativeExact : Prop :=
  ∀ {F : Type*} [Field F] (E : EffectiveField F) (order : StorageOrder 1)
    (P : CodedPolynomial E),
    Valid E order (derivativeCode E order P) ∧
      polynomial E (derivativeCode E order P) = (polynomial E P).derivative

variable [LinearOrder F]

def endpointContributionCode (E : EffectiveField F) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (Q P : CodedPolynomial E) (t : Endpoint E) (included : Bool) : ℤ :=
  if included then
    match t with
    | .finite c => if pointSign E O order c P = 0 then (pointSign E O order c Q : ℤ) else 0
    | .bot | .top => 0
  else 0

/-- A finite computation of the query using the coded signed remainder algorithm
and exact point evaluation at the included finite endpoints. -/
def queryCode (E : EffectiveField F) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (Q P : CodedPolynomial E) (a b : Endpoint E)
    (left right : Bool) : ℤ :=
  let numerator := mulEntries E.toEffectiveRing order Q (derivativeCode E order P)
  let l := chain E order numerator P
  variation E O order true a l - variation E O order false b l +
    endpointContributionCode E O order Q P a left + endpointContributionCode E O order Q P b right

def QueryCodeType :=
  ∀ {F : Type*} [Field F] [LinearOrder F] (E : EffectiveField F),
    EffectiveOrder E.toEffectiveRing → StorageOrder 1 →
    CodedPolynomial E → CodedPolynomial E → Endpoint E → Endpoint E → Bool → Bool → ℤ

end Codes

def EffectiveQuery : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (Q P : CodedPolynomial E) (a b : Endpoint E) (left right : Bool),
    Valid E order Q → Valid E order P → polynomial E P ≠ 0 →
    realEndpoint E a < realEndpoint E b →
    queryCode E O order Q P a b left right =
      intervalQuery (realPolynomial E Q) (realPolynomial E P)
        (realEndpoint E a) (realEndpoint E b) left right

def EffectiveRootCount : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (P : CodedPolynomial E) (a b : Endpoint E) (left right : Bool),
    Valid E order P → polynomial E P ≠ 0 → realEndpoint E a < realEndpoint E b →
    queryCode E O order (monomialCode E 0 (oneCode E)) P a b left right =
      ((intervalRoots (realPolynomial E P) (realEndpoint E a) (realEndpoint E b) left right).card : ℤ)

end Specs.JointGeometry.GEO02_C06_02
