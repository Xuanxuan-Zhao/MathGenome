import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_03
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Coprime.Basic

namespace Specs.GEO02.Xgcd

open JointGeometry Specs.GEO02.UnitDivision Specs.GEO02.Arithmetic

universe u

variable {K : Type u} [Field K]

abbrev Code (F : EffectiveField K) := {c // F.toScalarCoding.Valid c}

def zeroCode (F : EffectiveField K) : Code F := ⟨F.zeroCode, 0, F.zero_correct⟩

def oneEntries (F : EffectiveField K) : Entries F.toEffectiveRing :=
  [(fun _ => 0, ⟨F.oneCode, 1, F.one_correct⟩)]

theorem isZero_iff (F : EffectiveField K) (a : Code F) :
    isZero F.toEffectiveRing a = true ↔ F.toScalarCoding.value a.val = 0 := by
  simpa only [isZero, ScalarCoding.value, F.zero_correct, Option.getD_some] using
    (F.equal.run (a.val, F.zeroCode) ⟨a.property, ⟨0, F.zero_correct⟩⟩).property

def invCode (F : EffectiveField K) (a : Code F) : Code F :=
  if h : isZero F.toEffectiveRing a = true then zeroCode F
  else
    let c := F.inv.run a.val ⟨a.property, fun h0 => h ((isZero_iff F a).2 h0)⟩
    ⟨c.val, _, c.property⟩

def leadCode (F : EffectiveField K) (a : Entries F.toEffectiveRing) : Code F :=
  lookup F.toEffectiveRing (fun _ => natDegree (storage a)) a

def divideEntries (F : EffectiveField K) (order : StorageOrder 1)
    (a b : Entries F.toEffectiveRing) : Entries F.toEffectiveRing × Entries F.toEffectiveRing :=
  if b.isEmpty then ([], a)
  else divideLoop F.toEffectiveRing order (invCode F (leadCode F b)) b
    (natDegree (storage b)) (natDegree (storage a) + 1) a

structure Bezout (F : EffectiveField K) where
  gcd : Entries F.toEffectiveRing
  left : Entries F.toEffectiveRing
  right : Entries F.toEffectiveRing

/-- Descend on the second remainder and substitute the division equation on return. -/
def euclid (F : EffectiveField K) (order : StorageOrder 1) :
    ℕ → Entries F.toEffectiveRing → Entries F.toEffectiveRing → Bezout F
  | 0, a, _ => ⟨a, oneEntries F, []⟩
  | fuel + 1, a, b =>
    if b.isEmpty then ⟨a, oneEntries F, []⟩
    else
      let (q, r) := divideEntries F order a b
      let w := euclid F order fuel b r
      ⟨w.gcd, w.right, addEntries F.toEffectiveRing order w.left
        (negEntries F.toEffectiveRing (mulEntries F.toEffectiveRing order w.right q))⟩

structure Result (F : EffectiveField K) extends Bezout F where
  leftQuotient : Entries F.toEffectiveRing
  rightQuotient : Entries F.toEffectiveRing

def normalize (F : EffectiveField K) (order : StorageOrder 1) (w : Bezout F) : Bezout F :=
  if w.gcd.isEmpty then w
  else
    let c : Entries F.toEffectiveRing := [(fun _ => 0, invCode F (leadCode F w.gcd))]
    ⟨mulEntries F.toEffectiveRing order c w.gcd,
      mulEntries F.toEffectiveRing order c w.left,
      mulEntries F.toEffectiveRing order c w.right⟩

def xgcd (F : EffectiveField K) (order : StorageOrder 1) (a b : Entries F.toEffectiveRing) :
    Result F :=
  let w := normalize F order (euclid F order (natDegree (storage b) + 1) a b)
  ⟨w, (divideEntries F order a w.gcd).1, (divideEntries F order b w.gcd).1⟩

def modularInverse (F : EffectiveField K) (order : StorageOrder 1)
    (a m : Entries F.toEffectiveRing) : Entries F.toEffectiveRing :=
  (divideEntries F order (xgcd F order a m).left m).2

def xgcdType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K), StorageOrder 1 →
    Entries F.toEffectiveRing → Entries F.toEffectiveRing → Result F

def modularInverseType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K), StorageOrder 1 →
    Entries F.toEffectiveRing → Entries F.toEffectiveRing → Entries F.toEffectiveRing

abbrev Valid {F : EffectiveField K} (o : StorageOrder 1) (a : Entries F.toEffectiveRing) :=
  (storage a).Valid F.toScalarCoding o

noncomputable abbrev denote {F : EffectiveField K} (a : Entries F.toEffectiveRing) :=
  (storage a).denoteUnivariate F.toScalarCoding

def entriesCover : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1) (a : Polynomial K),
    ∃ s : Entries F.toEffectiveRing, Valid (F := F) o s ∧ denote (F := F) s = a

/-- A normalized gcd includes the zero case and the universal property for all divisors. -/
def IsMonicGcd (a b d : Polynomial K) : Prop :=
  (d = 0 ↔ a = 0 ∧ b = 0) ∧ (d ≠ 0 → d.Monic) ∧
    d ∣ a ∧ d ∣ b ∧ ∀ c : Polynomial K, c ∣ a → c ∣ b → c ∣ d

def xgcdExact : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1)
    (a b : Entries F.toEffectiveRing), Valid (F := F) o a → Valid (F := F) o b →
    let w := xgcd F o a b
    let A := denote (F := F) a
    let B := denote (F := F) b
    let D := denote (F := F) w.gcd
    Valid (F := F) o w.gcd ∧ Valid (F := F) o w.left ∧ Valid (F := F) o w.right ∧
    Valid (F := F) o w.leftQuotient ∧ Valid (F := F) o w.rightQuotient ∧
    IsMonicGcd A B D ∧ D = denote (F := F) w.left * A + denote (F := F) w.right * B ∧
    A = D * denote (F := F) w.leftQuotient ∧ B = D * denote (F := F) w.rightQuotient

def gcdUnique : Prop :=
  ∀ {K : Type u} [Field K] (a b d e : Polynomial K),
    IsMonicGcd a b d → IsMonicGcd a b e → d = e

def modularInverseExact : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1)
    (a m : Entries F.toEffectiveRing), Valid (F := F) o a → Valid (F := F) o m →
    let A := denote (F := F) a
    let M := denote (F := F) m
    IsCoprime A M →
    let i := modularInverse F o a m
    Valid (F := F) o i ∧ (M ≠ 0 → (denote (F := F) i).degree < M.degree) ∧
      M ∣ A * denote (F := F) i - 1

end Specs.GEO02.Xgcd
