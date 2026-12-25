import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_RootIsolation

namespace Specs.JointGeometry.GEO02_C05_06_Enclosures

open _root_.JointGeometry (EffectiveField EffectiveOrder StorageOrder)
open _root_.JointGeometry.Specs (IsCompleteIsolation IsolatesRoot)
open Specs.GEO02.EffectiveIndex (CodedPolynomial Valid polynomial realPolynomial)
open Specs.JointGeometry.GEO02_RootIsolation
  (Interval Refines acceptsRefinement candidate firstAccepted)

inductive Operation
  | add | mul | neg | inv
  deriving DecidableEq

noncomputable def value (op : Operation) (x y : ℝ) : ℝ :=
  match op with
  | .add => x + y
  | .mul => x * y
  | .neg => -x
  | .inv => x⁻¹

/-- Closed interval arithmetic. Unary operations use only the first interval. -/
def enclose {F : Type*} [Field F] [LinearOrder F] (op : Operation)
    (I J : F × F) : F × F :=
  match op with
  | .add => (I.1 + J.1, I.2 + J.2)
  | .mul =>
    let a := I.1 * J.1
    let b := I.1 * J.2
    let c := I.2 * J.1
    let d := I.2 * J.2
    (min (min a b) (min c d), max (max a b) (max c d))
  | .neg => (-I.2, -I.1)
  | .inv => (I.2⁻¹, I.1⁻¹)

def AwayFromZero (I : Interval) : Prop := I.2 < 0 ∨ 0 < I.1

instance (I : Interval) : Decidable (AwayFromZero I) :=
  inferInstanceAs (Decidable (I.2 < 0 ∨ 0 < I.1))

def Contains (I : Interval) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

/-- The whole closed enclosure lies inside the open isolator. -/
def Inside (enclosure isolator : Interval) : Prop :=
  isolator.1 < enclosure.1 ∧ enclosure.2 < isolator.2

instance (I J : Interval) : Decidable (Inside I J) :=
  inferInstanceAs (Decidable (J.1 < I.1 ∧ I.2 < J.2))

def select (L : List Interval) (B : Interval) : Option Interval :=
  L.find? fun I => decide (Inside B I)

def EncloseType := Operation → Interval → Interval → Interval
def rationalEnclose : EncloseType := enclose
def SelectType := List Interval → Interval → Option Interval

def Containment : Prop :=
  ∀ (op : Operation) (I J : Interval) (x y : ℝ),
    Contains I x → Contains J y → (op = .inv → AwayFromZero I) →
    Contains (enclose op I J) (value op x y)

/-- Both endpoint bounds approach the result as the input widths tend to zero
while the intervals contain the respective inputs. -/
def Convergence : Prop :=
  ∀ (op : Operation) (x y : ℝ), (op = .inv → x ≠ 0) →
    ∀ l u : ℝ, l < value op x y → value op x y < u →
      ∃ δ > (0 : ℝ), ∀ I J : Interval, Contains I x → Contains J y →
        (I.2 : ℝ) - I.1 < δ → (J.2 : ℝ) - J.1 < δ →
        l < ((enclose op I J).1 : ℝ) ∧ ((enclose op I J).2 : ℝ) < u

section Effective

variable {F : Type*} [Field F] [LinearOrder F] (E : EffectiveField F)
  (O : EffectiveOrder E.toEffectiveRing) (order : StorageOrder 1)

def acceptAway (P : CodedPolynomial E) (I J : Interval) : Bool :=
  acceptsRefinement E O order P I 1 J && decide (AwayFromZero J)

def acceptResult (op : Operation) (P Q : CodedPolynomial E) (I J : Interval)
    (L : List Interval) (B : Interval × Interval) : Bool :=
  acceptsRefinement E O order P I 1 B.1 &&
  acceptsRefinement E O order Q J 1 B.2 &&
  (if op = .inv then decide (AwayFromZero B.1) else true) &&
  (select L (enclose op B.1 B.2)).isSome

def AwayTestType := ∀ {F : Type*} [Field F] [LinearOrder F] (E : EffectiveField F),
  EffectiveOrder E.toEffectiveRing → StorageOrder 1 → CodedPolynomial E →
  Interval → Interval → Bool

def ResultTestType := ∀ {F : Type*} [Field F] [LinearOrder F] (E : EffectiveField F),
  EffectiveOrder E.toEffectiveRing → StorageOrder 1 → Operation →
  CodedPolynomial E → CodedPolynomial E → Interval → Interval →
  List Interval → (Interval × Interval) → Bool

def BracketsRoot (p : Polynomial ℝ) (I : Interval) (x : ℝ) : Prop :=
  (I.1 : ℝ) < x ∧ x < (I.2 : ℝ) ∧ p.eval x = 0

def AwayRefinement : Prop :=
  ∀ {K : Subfield ℝ} (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (P : CodedPolynomial E) (I : Interval) (x : ℝ),
    Valid E order P → polynomial E P ≠ 0 →
    IsolatesRoot (realPolynomial E P) I.1 I.2 →
    BracketsRoot (realPolynomial E P) I x → x ≠ 0 →
    ∃ h : ∃ n, (candidate (acceptAway E O order P I) n).isSome,
      let J := firstAccepted (acceptAway E O order P I) h
      Refines I J 1 ∧ IsolatesRoot (realPolynomial E P) J.1 J.2 ∧
        BracketsRoot (realPolynomial E P) J x ∧ AwayFromZero J

/-- Search rational refinements and select the unique output isolator whose
interior contains the closed enclosure. Reuse the same input for both slots
when applying a unary operation. -/
def ResultRefinement : Prop :=
  ∀ {K : Subfield ℝ} (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) (op : Operation) (P Q : CodedPolynomial E)
    (I J : Interval) (x y : ℝ) (p : Polynomial ℝ) (L : List Interval),
    Valid E order P → polynomial E P ≠ 0 →
    Valid E order Q → polynomial E Q ≠ 0 →
    IsolatesRoot (realPolynomial E P) I.1 I.2 → BracketsRoot (realPolynomial E P) I x →
    IsolatesRoot (realPolynomial E Q) J.1 J.2 → BracketsRoot (realPolynomial E Q) J y →
    (op = .inv → x ≠ 0) → IsCompleteIsolation p L → p.eval (value op x y) = 0 →
    ∃ h : ∃ n, (candidate (acceptResult E O order op P Q I J L) n).isSome,
      let B := firstAccepted (acceptResult E O order op P Q I J L) h
      Refines I B.1 1 ∧ Refines J B.2 1 ∧
      IsolatesRoot (realPolynomial E P) B.1.1 B.1.2 ∧
      IsolatesRoot (realPolynomial E Q) B.2.1 B.2.2 ∧
      BracketsRoot (realPolynomial E P) B.1 x ∧ BracketsRoot (realPolynomial E Q) B.2 y ∧
      (op = .inv → AwayFromZero B.1) ∧
      let C := enclose op B.1 B.2
      ∃ U : Interval, select L C = some U ∧ U ∈ L ∧ Inside C U ∧
        IsolatesRoot p U.1 U.2 ∧ BracketsRoot p U (value op x y) ∧
        ∀ V ∈ L, Inside C V → V = U

end Effective

end Specs.JointGeometry.GEO02_C05_06_Enclosures
