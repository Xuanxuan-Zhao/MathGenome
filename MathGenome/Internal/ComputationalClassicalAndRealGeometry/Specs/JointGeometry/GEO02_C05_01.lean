import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SquareFreeLoop
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Basic

namespace Specs.GEO02.SquareFree

open JointGeometry Polynomial Specs.GEO02.Arithmetic Specs.GEO02.UnitDivision
open Specs.GEO02.Xgcd
open scoped BigOperators

universe u

variable {K : Type u} [Field K]

private def powerCode (F : EffectiveField K) (a : Code F) : ℕ → Code F
  | 0 => ⟨F.oneCode, 1, F.one_correct⟩
  | n + 1 => mulCode F.toEffectiveRing (powerCode F a n) a

def inverseFrobenius (F : EffectiveField K) (s : ScalarEnumeration F.toScalarCoding)
    (p : ℕ) (a : Code F) : Code F :=
  let candidates := s.codes.attach.map fun c => (⟨c.val, s.valid c.val c.property⟩ : Code F)
  (candidates.find? fun b =>
    (F.equal.run ((powerCode F b p).val, a.val)
      ⟨(powerCode F b p).property, a.property⟩).val).getD (zeroCode F)

/-- Divide the exponents of the terms retained by the inverse of expansion. -/
def rootEntries (F : EffectiveField K) (o : StorageOrder 1)
    (s : ScalarEnumeration F.toScalarCoding) (p : ℕ) :
    Entries F.toEffectiveRing → Entries F.toEffectiveRing
  | [] => []
  | (a, b) :: bs =>
    let tail := rootEntries F o s p bs
    if p ∣ a 0 then
      addEntries F.toEffectiveRing o
        (consNonzero F.toEffectiveRing ((fun _ => a 0 / p), inverseFrobenius F s p b) []) tail
    else tail

/-- Entry j denotes the factor with multiplicity j + 1. -/
structure Factors (F : EffectiveField K) where
  bound : ℕ
  factor : ℕ → Entries F.toEffectiveRing

def unitFactors (F : EffectiveField K) : Factors F :=
  ⟨0, fun _ => oneEntries F⟩

def combine (F : EffectiveField K) (p : ℕ) (zs : List (Entries F.toEffectiveRing))
    (r : Factors F) : Factors F :=
  ⟨max zs.length (p * r.bound), fun j =>
    if p ∣ j + 1 then r.factor ((j + 1) / p - 1)
    else zs[j]?.getD (oneEntries F)⟩

def decomposeFuel (F : EffectiveField K) (o : StorageOrder 1)
    (s : ScalarEnumeration F.toScalarCoding) (p : ℕ) :
    ℕ → Entries F.toEffectiveRing → Factors F
  | 0, _ => unitFactors F
  | fuel + 1, f =>
    let r := SquareFreeLoop.decompose F o f
    let next :=
      if equalEntries F.toEffectiveRing r.residual (oneEntries F) then unitFactors F
      else decomposeFuel F o s p fuel (rootEntries F o s p r.residual)
    combine F p r.factors next

def decompose (F : EffectiveField K) (o : StorageOrder 1)
    (s : ScalarEnumeration F.toScalarCoding) (p : ℕ) (f : Entries F.toEffectiveRing) :
    Factors F :=
  decomposeFuel F o s p (natDegree (storage f) + 1) f

def decomposeType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (_o : StorageOrder 1),
    ScalarEnumeration F.toScalarCoding → ℕ → Entries F.toEffectiveRing → Factors F

/-- Every finite coefficient field has a finite table of valid codes covering its values. -/
def enumerationExists : Prop :=
  ∀ {K : Type u} [Field K] [Finite K] (F : EffectiveField K),
    Nonempty (ScalarEnumeration F.toScalarCoding)

def decomposeExact : Prop :=
  ∀ {K : Type u} [Field K] [Finite K] (F : EffectiveField K) (o : StorageOrder 1)
    (s : ScalarEnumeration F.toScalarCoding) (p : ℕ) [CharP K p]
    (f : Entries F.toEffectiveRing), Valid (F := F) o f → (denote (F := F) f).Monic →
    let r := decompose F o s p f
    let g := fun j => denote (F := F) (r.factor j)
    (∀ j, Valid (F := F) o (r.factor j) ∧ (g j).Monic ∧ Squarefree (g j)) ∧
    (∀ i j, i ≠ j → IsCoprime (g i) (g j)) ∧
    (∀ j, r.bound ≤ j → g j = 1) ∧
    denote (F := F) f = ∏ j ∈ Finset.range r.bound, g j ^ (j + 1)

end Specs.GEO02.SquareFree
