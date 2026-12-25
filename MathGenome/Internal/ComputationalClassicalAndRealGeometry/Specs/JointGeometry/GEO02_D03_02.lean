import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_01
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace JointGeometry.BoundedIdeal.UnitCertificate

open Coded

variable {k : Type*} [Field k] {n s : ℕ}

/-- There is no common zero over the algebraic closure of the input field. -/
def NoCommonZero (f : Fin s → Poly k n) : Prop :=
  ¬ ∃ x : Fin n → AlgebraicClosure k, ∀ i, MvPolynomial.aeval x (f i) = 0

def sharpBoundType : Prop :=
  ∀ {k : Type*} [Field k] (_ : EffectiveField k) {n s d : ℕ}
    (f : Fin s → Poly k n), 2 ≤ n → 3 ≤ d → (∀ i, (f i).totalDegree ≤ d) →
    (NoCommonZero f ↔ ∃ v, IsWitness (d ^ n) f 1 v)

variable {E : EffectiveField k} {order : StorageOrder n}

/-- A valid sparse representation is empty exactly when it represents zero. -/
def active (f : Fin s → Input E order) : Finset (Fin s) :=
  Finset.univ.filter fun i => ! (f i).val.isEmpty

def generators (f : Fin s → Input E order) :
    Fin (active f).card → Input E order :=
  fun j => f ((active f).orderEmbOfFin rfl j)

def unitInput (E : EffectiveField k) (order : StorageOrder n) : Input E order :=
  ⟨[(0, E.oneCode)], by
    refine ⟨by simp, ?_⟩
    intro e he
    simp only [List.mem_singleton] at he
    subst e
    refine ⟨⟨1, E.one_correct⟩, ?_⟩
    simp [ScalarCoding.value, E.one_correct]⟩

abbrev Certificate (d : ℕ) (f : Fin s → Input E order) :=
  Solution (d ^ n) (generators f)

/-- Give the deleted zero generators zero multipliers and restore the original order. -/
noncomputable def restore (A : Finset (Fin s)) (w : Fin A.card → Poly k n) :
    Fin s → Poly k n :=
  fun i => if hi : i ∈ A then w ((A.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

noncomputable def decodeCertificate (d : ℕ) (f : Fin s → Input E order)
    (x : Certificate d f) : Fin s → Poly k n :=
  restore (active f) (decode (d ^ n) (generators f) x)

def solveUnitType :=
  ∀ {k : Type*} [Field k] {n s : ℕ} {E : EffectiveField k} {order : StorageOrder n}
    (d : ℕ) (f : Fin s → Input E order), Option (Certificate d f)

def solveUnitValue : solveUnitType :=
  fun {_} _ {n _ E order} d f => Coded.solve (d ^ n) (generators f) (unitInput E order)

def solveUnitCorrectType : Prop :=
  ∀ {k : Type*} [Field k] {n s : ℕ} {E : EffectiveField k} {order : StorageOrder n}
    (d : ℕ) (f : Fin s → Input E order), 2 ≤ n → 3 ≤ d →
    (∀ i, (polynomial (f i)).totalDegree ≤ d) →
    match solveUnitValue d f with
    | some x =>
      NoCommonZero (fun i => polynomial (f i)) ∧
      IsWitness (d ^ n) (fun i => polynomial (f i)) 1 (decodeCertificate d f x) ∧
      verify (d ^ n) (generators f) (unitInput E order) x = true
    | none =>
      ∃ x : Fin n → AlgebraicClosure k, ∀ i, MvPolynomial.aeval x (polynomial (f i)) = 0

end JointGeometry.BoundedIdeal.UnitCertificate
