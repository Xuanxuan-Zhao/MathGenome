import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_Xgcd
import Mathlib.FieldTheory.RatFunc.Basic

namespace Specs.GEO02.RationalFunctions

open JointGeometry Polynomial
open Specs.GEO02.UnitDivision
open Specs.GEO02.Xgcd (Valid denote IsMonicGcd)

universe u

variable {K : Type u} [Field K]

/-- The interpretation of a numerator and nonzero denominator in the rational function field. -/
noncomputable def fraction (p q : Polynomial K) : RatFunc K :=
  algebraMap _ _ p / algebraMap _ _ q

def Reduced (p q : Polynomial K) : Prop :=
  q.Monic ∧ IsCoprime p q

abbrev FractionCode (F : EffectiveField K) :=
  Entries F.toEffectiveRing × Entries F.toEffectiveRing

def ValidFraction (F : EffectiveField K) (o : StorageOrder 1) (r : FractionCode F) : Prop :=
  Valid (F := F) o r.1 ∧ Valid (F := F) o r.2 ∧ denote (F := F) r.2 ≠ 0

noncomputable def value (F : EffectiveField K) (r : FractionCode F) : RatFunc K :=
  fraction (denote (F := F) r.1) (denote (F := F) r.2)

def Canonical (F : EffectiveField K) (o : StorageOrder 1) (r : FractionCode F) : Prop :=
  Valid (F := F) o r.1 ∧ Valid (F := F) o r.2 ∧
    Reduced (denote (F := F) r.1) (denote (F := F) r.2)

/-- Cancel the computed gcd and multiply both quotients by the same inverse leading coefficient. -/
def normalize (F : EffectiveField K) (o : StorageOrder 1) (r : FractionCode F) :
    FractionCode F :=
  let w := Xgcd.xgcd F o r.1 r.2
  let c : Entries F.toEffectiveRing :=
    [(fun _ => 0, Xgcd.invCode F (Xgcd.leadCode F w.rightQuotient))]
  (mulEntries F.toEffectiveRing o c w.leftQuotient,
    mulEntries F.toEffectiveRing o c w.rightQuotient)

def add (F : EffectiveField K) (o : StorageOrder 1) (r s : FractionCode F) :
    FractionCode F :=
  let mul := mulEntries F.toEffectiveRing o
  normalize F o (addEntries F.toEffectiveRing o (mul r.1 s.2) (mul s.1 r.2), mul r.2 s.2)

def mul (F : EffectiveField K) (o : StorageOrder 1) (r s : FractionCode F) :
    FractionCode F :=
  normalize F o (mulEntries F.toEffectiveRing o r.1 s.1, mulEntries F.toEffectiveRing o r.2 s.2)

def inv (F : EffectiveField K) (o : StorageOrder 1) (r : FractionCode F) : FractionCode F :=
  normalize F o (r.2, r.1)

def unaryType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K), StorageOrder 1 →
    FractionCode F → FractionCode F

def binaryType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K), StorageOrder 1 →
    FractionCode F → FractionCode F → FractionCode F

def reducedIffMonicGcd : Prop :=
  ∀ {K : Type u} [Field K] (p q : Polynomial K),
    Reduced p q ↔ q.Monic ∧ IsMonicGcd p q 1

def canonicalRepresentative : Prop :=
  ∀ {K : Type u} [Field K] (_ : EffectiveField K) (x : RatFunc K),
    ∃! r : Polynomial K × Polynomial K, Reduced r.1 r.2 ∧ fraction r.1 r.2 = x

def canonicalZero : Prop :=
  ∀ {K : Type u} [Field K] (p q : Polynomial K), Reduced p q →
    (fraction p q = 0 ↔ (p, q) = (0, 1))

def canonicalCodesCover : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1) (x : RatFunc K),
    ∃ r : FractionCode F, Canonical F o r ∧ value F r = x

def normalizeExact : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1) (r : FractionCode F),
    ValidFraction F o r →
    Canonical F o (normalize F o r) ∧ value F (normalize F o r) = value F r

def addExact : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1) (r s : FractionCode F),
    Canonical F o r → Canonical F o s →
    Canonical F o (add F o r s) ∧ value F (add F o r s) = value F r + value F s

def mulExact : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1) (r s : FractionCode F),
    Canonical F o r → Canonical F o s →
    Canonical F o (mul F o r s) ∧ value F (mul F o r s) = value F r * value F s

def invExact : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1) (r : FractionCode F),
    Canonical F o r → value F r ≠ 0 →
    Canonical F o (inv F o r) ∧ value F (inv F o r) = (value F r)⁻¹

end Specs.GEO02.RationalFunctions
