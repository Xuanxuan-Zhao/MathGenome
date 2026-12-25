import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_AlgebraicDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_02
import Mathlib.Data.Rat.Encodable

namespace Specs.JointGeometry.GEO02_RootIsolation

open _root_.JointGeometry (EffectiveField EffectiveOrder StorageOrder ScalarCoding)
open Specs.GEO02.EffectiveIndex
open Specs.GEO02.Arithmetic (negCode mulCode isZero)
open Specs.JointGeometry.GEO02_C06_02 (natCode queryCode)
open Polynomial

abbrev Interval := ℚ × ℚ

private def integerCode {F : Type*} [Field F] (E : EffectiveField F) : ℤ → Code E
  | .ofNat n => natCode E n
  | .negSucc n => negCode E.toEffectiveRing (natCode E (n + 1))

/-- Encode rational endpoints by exact field arithmetic. -/
def rationalCode {F : Type*} [Field F] (E : EffectiveField F) (q : ℚ) : Code E :=
  let d := natCode E q.den
  if h : isZero E.toEffectiveRing d = false then
    let inv := E.inv.run d.val ⟨d.property, fun hz => Bool.false_ne_true
      (h.symm.trans ((isZero_iff E d).mpr hz))⟩
    mulCode E.toEffectiveRing (integerCode E q.num) ⟨inv.val, ⟨_, inv.property⟩⟩
  else zeroCode E

section

variable {F : Type*} [Field F] [LinearOrder F] (E : EffectiveField F) (O : EffectiveOrder E.toEffectiveRing)
  (order : StorageOrder 1) (P : CodedPolynomial E)

def count (a b : Endpoint E) : ℤ :=
  queryCode E O order (monomialCode E 0 (oneCode E)) P a b false false

def acceptsInterval (I : Interval) : Bool :=
  decide (I.1 < I.2) &&
  decide (pointSign E O order (rationalCode E I.1) P ≠ 0) &&
  decide (pointSign E O order (rationalCode E I.2) P ≠ 0) &&
  decide (count E O order P (.finite (rationalCode E I.1))
    (.finite (rationalCode E I.2)) = 1)

def acceptsList (L : List Interval) : Bool :=
  decide ((L.length : ℤ) = count E O order P .bot .top) &&
  decide (L.Pairwise fun I J => I.2 ≤ J.1) &&
  L.all (acceptsInterval E O order P)

/-- Strictly inside the input interval, with the requested upper bound on width. -/
def Refines (I J : Interval) (width : ℚ) : Prop :=
  I.1 < J.1 ∧ J.2 < I.2 ∧ J.2 - J.1 ≤ width

instance (I J : Interval) (width : ℚ) : Decidable (Refines I J width) :=
  inferInstanceAs (Decidable (I.1 < J.1 ∧ J.2 < I.2 ∧ J.2 - J.1 ≤ width))

def acceptsRefinement (I : Interval) (width : ℚ) (J : Interval) : Bool :=
  decide (Refines I J width) && acceptsInterval E O order P J

end

/-- Try a candidate in the natural-number enumeration of encodings. -/
def candidate {A : Type} [Encodable A] (accept : A → Bool) (n : ℕ) : Option A :=
  (Encodable.decode n).filter accept

/-- Run the enumeration until the first successful test. Its existence proof
justifies termination and supplies no computational input. -/
def firstAccepted {A : Type} [Encodable A] (accept : A → Bool)
    (h : ∃ n, (candidate accept n).isSome) : A :=
  (candidate accept (Nat.find h)).get (Nat.find_spec h)

open _root_.JointGeometry.Specs (IsCompleteIsolation IsolatesRoot)

def Isolation : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (P : CodedPolynomial E),
    Valid E order P → polynomial E P ≠ 0 →
    ∃ h : ∃ n, (candidate (acceptsList E O order P) n).isSome,
      IsCompleteIsolation (realPolynomial E P) (firstAccepted (acceptsList E O order P) h)

def Refinement : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (P : CodedPolynomial E) (I : Interval) (width : ℚ),
    Valid E order P → polynomial E P ≠ 0 →
    IsolatesRoot (realPolynomial E P) I.1 I.2 → 0 < width →
    ∃ h : ∃ n, (candidate (acceptsRefinement E O order P I width) n).isSome,
      let J := firstAccepted (acceptsRefinement E O order P I width) h
      Refines I J width ∧ IsolatesRoot (realPolynomial E P) J.1 J.2

def CountType := ∀ {F : Type*} [Field F] [LinearOrder F] (E : EffectiveField F),
  EffectiveOrder E.toEffectiveRing → StorageOrder 1 → CodedPolynomial E →
  Endpoint E → Endpoint E → ℤ

def ListTestType := ∀ {F : Type*} [Field F] [LinearOrder F] (E : EffectiveField F),
  EffectiveOrder E.toEffectiveRing → StorageOrder 1 → CodedPolynomial E →
  List Interval → Bool

def RefinementTestType := ∀ {F : Type*} [Field F] [LinearOrder F] (E : EffectiveField F),
  EffectiveOrder E.toEffectiveRing → StorageOrder 1 → CodedPolynomial E →
  Interval → ℚ → Interval → Bool

def SearchType := ∀ {A : Type} [Encodable A] (accept : A → Bool),
  (∃ n, (candidate accept n).isSome) → A

end Specs.JointGeometry.GEO02_RootIsolation
