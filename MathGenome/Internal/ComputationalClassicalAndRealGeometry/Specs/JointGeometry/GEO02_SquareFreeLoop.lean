import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_Xgcd
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Multiplicity

namespace Specs.GEO02.SquareFreeLoop

open JointGeometry Specs.GEO02.Arithmetic Specs.GEO02.UnitDivision Specs.GEO02.Xgcd
open Polynomial

universe u

variable {K : Type u} [Field K]

private def natCode (F : EffectiveField K) : ℕ → Code F
  | 0 => zeroCode F
  | n + 1 => addCode F.toEffectiveRing (natCode F n) ⟨F.oneCode, 1, F.one_correct⟩

/-- Differentiate sparse entries using only coefficient arithmetic and natural exponents. -/
def derivativeEntries (F : EffectiveField K) (o : StorageOrder 1) :
    Entries F.toEffectiveRing → Entries F.toEffectiveRing
  | [] => []
  | (a, b) :: bs =>
    let tail := derivativeEntries F o bs
    if a 0 = 0 then tail
    else
      let c := mulCode F.toEffectiveRing (natCode F (a 0)) b
      addEntries F.toEffectiveRing o
        (consNonzero F.toEffectiveRing ((fun _ => a 0 - 1), c) []) tail

structure Output (F : EffectiveField K) where
  remaining : Entries F.toEffectiveRing
  residual : Entries F.toEffectiveRing
  factors : List (Entries F.toEffectiveRing)

/-- The list starts at multiplicity one and records one quotient per executed stage. -/
def stages (F : EffectiveField K) (o : StorageOrder 1) :
    ℕ → Entries F.toEffectiveRing → Entries F.toEffectiveRing → Output F
  | 0, w, c => ⟨w, c, []⟩
  | fuel + 1, w, c =>
    if equalEntries F.toEffectiveRing w (oneEntries F) then ⟨w, c, []⟩
    else
      let g := xgcd F o w c
      let r := stages F o fuel g.gcd g.rightQuotient
      { r with factors := g.leftQuotient :: r.factors }

def decompose (F : EffectiveField K) (o : StorageOrder 1) (f : Entries F.toEffectiveRing) :
    Output F :=
  let g := xgcd F o f (derivativeEntries F o f)
  stages F o (natDegree (storage f) + 1) g.leftQuotient g.gcd

def decomposeType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K), StorageOrder 1 →
    Entries F.toEffectiveRing → Output F

def derivativeType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K), StorageOrder 1 →
    Entries F.toEffectiveRing → Entries F.toEffectiveRing

def stagesType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K), StorageOrder 1 →
    ℕ → Entries F.toEffectiveRing → Entries F.toEffectiveRing → Output F

def derivativeExact : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1)
    (f : Entries F.toEffectiveRing), Valid (F := F) o f →
    Valid (F := F) o (derivativeEntries F o f) ∧
      denote (F := F) (derivativeEntries F o f) = derivative (denote (F := F) f)

/-- The full list is interpreted with implicit unit factors after its last entry. -/
def decomposeExact : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1)
    (f : Entries F.toEffectiveRing), (Finite K ∨ ringChar K = 0) →
    Valid (F := F) o f → (denote (F := F) f).Monic →
    let P := denote (F := F)
    let r := decompose F o f
    Valid (F := F) o r.remaining ∧ P r.remaining = 1 ∧
    Valid (F := F) o r.residual ∧ (P r.residual).Monic ∧
    (∀ z ∈ r.factors, Valid (F := F) o z ∧ (P z).Monic) ∧
    (∀ q : Polynomial K, Irreducible q →
      let m := multiplicity q (P f)
      multiplicity q (P r.residual) = (if ringChar K ∣ m then m else 0) ∧
      ∀ j : ℕ, multiplicity q (P (r.factors[j]?.getD (oneEntries F))) =
        (if m = j + 1 ∧ ¬ ringChar K ∣ m then 1 else 0)) ∧
    (ringChar K = 0 → P r.residual = 1) ∧
    (derivative (P f) = 0 → r.factors = [] ∧ P r.residual = P f)

end Specs.GEO02.SquareFreeLoop
