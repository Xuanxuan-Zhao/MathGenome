import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_Xgcd
import Mathlib.Algebra.Polynomial.BigOperators

namespace Specs.GEO02.HenselCorrection

open JointGeometry Specs.GEO02.UnitDivision Specs.GEO02.Xgcd

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- The product of all factors other than the one at index `i`. -/
noncomputable def complement (g : Fin n → Polynomial K) (i : Fin n) : Polynomial K :=
  ∏ j ∈ Finset.univ.erase i, g j

/-- Size and coprimality hypotheses for one Hensel correction over the residue field. -/
def Admissible (g : Fin n → Polynomial K) (err : Polynomial K) : Prop :=
  (∀ i, (g i).Monic) ∧ (∀ i, 0 < (g i).natDegree) ∧
    Pairwise (fun i j => IsCoprime (g i) (g j)) ∧
    err.degree < ((∑ i, (g i).natDegree : ℕ) : WithBot ℕ)

def IsCorrection (g : Fin n → Polynomial K) (err : Polynomial K)
    (v : Fin n → Polynomial K) : Prop :=
  (∀ i, (v i).degree < (g i).degree) ∧ err = ∑ i, v i * complement g i

/-- Multiply the complementary factors, invert the product modulo the omitted factor,
and take the remainder after multiplication by the error. -/
def corrections (F : EffectiveField K) (o : StorageOrder 1)
    (g : Fin n → Entries F.toEffectiveRing) (err : Entries F.toEffectiveRing) :
    Fin n → Entries F.toEffectiveRing := fun i =>
  let other := ((List.finRange n).filter fun j => j != i).foldr
    (fun j w => mulEntries F.toEffectiveRing o (g j) w) (oneEntries F)
  let inv := modularInverse F o other (g i)
  (divideEntries F o (mulEntries F.toEffectiveRing o err inv) (g i)).2

def correctionsType :=
  ∀ {K : Type u} [Field K] {n : ℕ} (F : EffectiveField K), StorageOrder 1 →
    (Fin n → Entries F.toEffectiveRing) → Entries F.toEffectiveRing →
    Fin n → Entries F.toEffectiveRing

def correctionsExact : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (F : EffectiveField K) (o : StorageOrder 1)
    (g : Fin n → Entries F.toEffectiveRing) (err : Entries F.toEffectiveRing),
    (∀ i, Valid (F := F) o (g i)) → Valid (F := F) o err →
    let d := denote (F := F)
    Admissible (fun i => d (g i)) (d err) →
    let v := corrections F o g err
    (∀ i, Valid (F := F) o (v i)) ∧
    IsCorrection (fun i => d (g i)) (d err) (fun i => d (v i)) ∧
    ∀ w, IsCorrection (fun i => d (g i)) (d err) w → w = fun i => d (v i)

def existsUniqueCorrection : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (g : Fin n → Polynomial K) (err : Polynomial K),
    Admissible g err → ∃! v, IsCorrection g err v

end Specs.GEO02.HenselCorrection
