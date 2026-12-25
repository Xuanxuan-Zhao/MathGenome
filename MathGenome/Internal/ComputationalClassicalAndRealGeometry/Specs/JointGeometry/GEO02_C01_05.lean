import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_Xgcd
import Mathlib.RingTheory.Coprime.Lemmas

namespace Specs.GEO02.CRT

open JointGeometry Specs.GEO02.UnitDivision Specs.GEO02.Xgcd
open scoped BigOperators

universe u

def GoodModuli {R : Type*} [CommRing R] {s : ℕ} (m : Fin s → R) : Prop :=
  0 < s ∧ (∀ i, m i ≠ 0 ∧ ¬ IsUnit (m i)) ∧
    Pairwise (fun i j => IsCoprime (m i) (m j))

def Satisfies {R : Type*} [CommRing R] {s : ℕ} (m a : Fin s → R) (r : R) : Prop :=
  ∀ i, m i ∣ r - a i

def indicesExcept {s : ℕ} (i : Fin s) : List (Fin s) :=
  (List.finRange s).filter (fun j => decide (j ≠ i))

def intReconstruct {s : ℕ} (m a : Fin s → ℤ) : ℤ :=
  let product := ((List.finRange s).map m).prod
  let sum := ((List.finRange s).map fun i =>
    let partialProduct := ((indicesExcept i).map m).prod
    a i * (partialProduct * Int.gcdA partialProduct (m i))).sum
  sum % product

def intVerify {s : ℕ} (m a : Fin s → ℤ) (r : ℤ) : Bool :=
  let product := ((List.finRange s).map m).prod
  decide (0 ≤ r ∧ r < (product.natAbs : ℤ)) &&
    (List.finRange s).all (fun i => decide ((r - a i) % m i = 0))

def intReconstructType := ∀ {s : ℕ}, (Fin s → ℤ) → (Fin s → ℤ) → ℤ
def intVerifyType := ∀ {s : ℕ}, (Fin s → ℤ) → (Fin s → ℤ) → ℤ → Bool

def intExact : Prop :=
  ∀ {s : ℕ} (m a : Fin s → ℤ), GoodModuli m →
    let M := ∏ i, m i
    let r := intReconstruct m a
    (∀ x, Satisfies m a x ↔ M ∣ x - r) ∧
    (∀ x, x = r ↔ (0 ≤ x ∧ x < (M.natAbs : ℤ)) ∧ Satisfies m a x) ∧
    (∀ x, 0 ≤ x → Satisfies m a x → r ≤ x) ∧
    (∀ x, intVerify m a x = true ↔ x = r)

variable {K : Type u} [Field K]

def polyProduct (F : EffectiveField K) (o : StorageOrder 1) {s : ℕ}
    (m : Fin s → Entries F.toEffectiveRing) (indices : List (Fin s)) :
    Entries F.toEffectiveRing :=
  (indices.map m).foldr (mulEntries F.toEffectiveRing o) (oneEntries F)

def polyReconstruct (F : EffectiveField K) (o : StorageOrder 1) {s : ℕ}
    (m a : Fin s → Entries F.toEffectiveRing) : Entries F.toEffectiveRing :=
  let product := polyProduct F o m (List.finRange s)
  let term := fun i =>
    let partialProduct := polyProduct F o m (indicesExcept i)
    let inv := modularInverse F o partialProduct (m i)
    mulEntries F.toEffectiveRing o (a i) (mulEntries F.toEffectiveRing o partialProduct inv)
  let sum := ((List.finRange s).map term).foldr (addEntries F.toEffectiveRing o) []
  (divideEntries F o sum product).2

def polyVerify (F : EffectiveField K) (o : StorageOrder 1) {s : ℕ}
    (m a : Fin s → Entries F.toEffectiveRing) (r : Entries F.toEffectiveRing) : Bool :=
  let product := polyProduct F o m (List.finRange s)
  decide (Arithmetic.degree (storage r) < Arithmetic.degree (storage product)) &&
    (List.finRange s).all (fun i =>
      let diff := addEntries F.toEffectiveRing o r (negEntries F.toEffectiveRing (a i))
      (divideEntries F o diff (m i)).2.isEmpty)

def polyReconstructType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K), StorageOrder 1 → ∀ {s : ℕ},
    (Fin s → Entries F.toEffectiveRing) → (Fin s → Entries F.toEffectiveRing) →
    Entries F.toEffectiveRing

def polyVerifyType :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K), StorageOrder 1 → ∀ {s : ℕ},
    (Fin s → Entries F.toEffectiveRing) → (Fin s → Entries F.toEffectiveRing) →
    Entries F.toEffectiveRing → Bool

def polyExact : Prop :=
  ∀ {K : Type u} [Field K] (F : EffectiveField K) (o : StorageOrder 1) {s : ℕ}
    (m a : Fin s → Entries F.toEffectiveRing),
    (∀ i, Valid (F := F) o (m i)) → (∀ i, Valid (F := F) o (a i)) →
    let ms := fun i => denote (F := F) (m i)
    let as := fun i => denote (F := F) (a i)
    GoodModuli ms →
    let M := ∏ i, ms i
    let out := polyReconstruct F o m a
    let r := denote (F := F) out
    Valid (F := F) o out ∧
    (∀ x : Polynomial K, Satisfies ms as x ↔ M ∣ x - r) ∧
    (∀ x : Polynomial K, x = r ↔ x.degree < M.degree ∧ Satisfies ms as x) ∧
    (∀ x : Entries F.toEffectiveRing, Valid (F := F) o x →
      (polyVerify F o m a x = true ↔ denote (F := F) x = r))

end Specs.GEO02.CRT
