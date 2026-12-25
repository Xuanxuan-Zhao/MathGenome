import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import Mathlib.Data.Fintype.Prod

/-! # Pair processing for the certified Buchberger algorithm -/

universe u v

set_option linter.checkUnivs false

namespace Specs.JointGeometry.Groebner

open MvPolynomial
open _root_.JointGeometry.Groebner (DivisionState)
open scoped BigOperators

/-- An unordered pair of distinct positions, oriented by increasing position. -/
abbrev CriticalPair (s : ℕ) := { p : Fin s × Fin s // p.1 < p.2 }

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K

/-- The current ordered basis candidates, their input vectors, the pending pairs, and
the coefficient vectors stored for resolved pairs. All index types are finite. -/
structure PairQueueState (F : List P) where
  entries : List P
  inputCoeffs : Fin entries.length → Fin F.length → P
  pending : Finset (CriticalPair entries.length)
  resolved : CriticalPair entries.length → Option (Fin entries.length → P)

def pairQueueStateType :=
  ∀ {n : ℕ} {K : Type u} [Field K], List (MvPolynomial (Fin n) K) → Type u

abbrev pairQueueStateValue {n : ℕ} {K : Type u} [Field K] (F : List (MvPolynomial (Fin n) K)) :=
  PairQueueState F

def criticalPairType := ℕ → Type

abbrev criticalPairValue : criticalPairType := CriticalPair

def monicNormalizationType :=
  ∀ {n : ℕ} {K : Type u} [Field K], MonomialOrder.{0, v} (Fin n) → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K

noncomputable def monicNormalizationValue (m : MonomialOrder.{0, v} (Fin n)) (f : P) : P :=
  C (m.leadingCoeff f)⁻¹ * f

def isValidPairQueueType :=
  ∀ {n : ℕ} {K : Type u} [Field K], MonomialOrder.{0, v} (Fin n) →
    {F : List (MvPolynomial (Fin n) K)} → PairQueueState F → Prop

/-- Validity checks monicity, the input identities, and the exact partition into pending
pairs and pairs with a bounded representation in the stored orientation. -/
def isValidPairQueueValue (m : MonomialOrder.{0, v} (Fin n)) {F : List P}
    (state : PairQueueState F) : Prop :=
  (∀ i, m.leadingCoeff (state.entries.get i) = 1 ∧
    state.entries.get i = ∑ j, state.inputCoeffs i j * F.get j) ∧
  (∀ p, p ∈ state.pending ↔ state.resolved p = none) ∧
  ∀ p c, state.resolved p = some c →
    isBoundedPairRepresentationValue m state.entries
      (state.entries.get p.val.1) (state.entries.get p.val.2) c

def initialPairQueueType :=
  ∀ {n : ℕ} {K : Type u} [Field K], MonomialOrder.{0, v} (Fin n) →
    (F : List (MvPolynomial (Fin n) K)) → PairQueueState F

/-- Filter the input by position, keeping the order and all nonzero occurrences.
Each surviving input vector has just the normalization scalar at its original position. -/
noncomputable def initialPairQueueValue (m : MonomialOrder.{0, v} (Fin n))
    (F : List P) : PairQueueState F := by
  classical
  let indices := (List.finRange F.length).filter (fun j => F.get j ≠ 0)
  let G := indices.map fun j => monicNormalizationValue m (F.get j)
  exact
    { entries := G
      inputCoeffs := fun i j =>
        let k := indices.get (Fin.cast (List.length_map _) i)
        if j = k then C (m.leadingCoeff (F.get k))⁻¹ else 0
      pending := Finset.univ
      resolved := fun _ => none }

def resolvePairType :=
  ∀ {n : ℕ} {K : Type u} [Field K] {F : List (MvPolynomial (Fin n) K)}, (state : PairQueueState F) →
    CriticalPair state.entries.length → (Fin state.entries.length → MvPolynomial (Fin n) K) → PairQueueState F

/-- Remove the processed pair and store its representation. -/
def resolvePairValue {F : List P} (state : PairQueueState F)
    (p : CriticalPair state.entries.length) (c : Fin state.entries.length → P) :
    PairQueueState F :=
  { state with
    pending := state.pending.erase p
    resolved := Function.update state.resolved p (some c) }

/-- Restrict an extended pair to the old positions when its larger position is old. -/
def restrictCriticalPairValue {s t : ℕ} (p : CriticalPair t) :
    Option (CriticalPair s) :=
  if h : p.val.2.val < s then
    some ⟨(⟨p.val.1.val, lt_trans p.property h⟩, ⟨p.val.2.val, h⟩), p.property⟩
  else none

def restrictCriticalPairType := ∀ {s t : ℕ}, CriticalPair t → Option (CriticalPair s)

/-- Extend a coefficient vector along the append of one list entry. -/
def appendCoefficientValue {A : Type u} {L : List A} {a : A} {B : Type*}
    (old : Fin L.length → B) (last : B) (i : Fin (L ++ [a]).length) : B :=
  Fin.lastCases last old (Fin.cast (by simp) i)

def appendCoefficientType :=
  ∀ {A : Type u} {L : List A} {a : A} {B : Type*},
    (Fin L.length → B) → B → Fin (L ++ [a]).length → B

def adjoinRemainderType :=
  ∀ {n : ℕ} {K : Type u} [Field K], MonomialOrder.{0, v} (Fin n) →
    {F : List (MvPolynomial (Fin n) K)} → (state : PairQueueState F) → CriticalPair state.entries.length →
    (Fin state.entries.length → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K → PairQueueState F

/-- Insert the normalized remainder. Compute its input vector by subtracting the quotient
multiples from the oriented critical combination, then scaling. Extend old certificates
by zero and give the processed pair the leading coefficient of the remainder in the new slot. -/
noncomputable def adjoinRemainderValue (m : MonomialOrder.{0, v} (Fin n))
    {F : List P} (state : PairQueueState F) (p : CriticalPair state.entries.length)
    (q : Fin state.entries.length → P) (r : P) : PairQueueState F :=
  let g := state.entries.get p.val.1
  let h := state.entries.get p.val.2
  let L := m.degree g ⊔ m.degree h
  let c : Fin F.length → P := fun j =>
    C (m.leadingCoeff r)⁻¹ *
      (monomial (L - m.degree g) 1 * state.inputCoeffs p.val.1 j -
        monomial (L - m.degree h) 1 * state.inputCoeffs p.val.2 j -
        ∑ i, q i * state.inputCoeffs i j)
  let a := monicNormalizationValue m r
  let oldPair := fun t : CriticalPair (state.entries ++ [a]).length =>
    restrictCriticalPairValue (s := state.entries.length) t
  { entries := state.entries ++ [a]
    inputCoeffs := appendCoefficientValue state.inputCoeffs c
    pending := Finset.univ.filter fun t =>
      (oldPair t).elim true (fun t' => decide (t' ∈ state.pending.erase p))
    resolved := fun t =>
      match oldPair t with
      | none => none
      | some t' =>
        if t' = p then
          some (appendCoefficientValue q (C (m.leadingCoeff r)))
        else
          (state.resolved t').map (fun d => appendCoefficientValue d 0) }

def pairQueueStepType :=
  ∀ {n : ℕ} {K : Type u} [Field K], MonomialOrder.{0, v} (Fin n) →
    {F : List (MvPolynomial (Fin n) K)} → PairQueueState F → PairQueueState F → Prop

/-- Process one pending pair. A directly checked bounded identity can replace division.
The division branch records the result of the complete ordered division trace. -/
def pairQueueStepValue (m : MonomialOrder.{0, v} (Fin n)) {F : List P}
    (before after : PairQueueState F) : Prop :=
  ∃ p ∈ before.pending,
    let G := before.entries
    let g := G.get p.val.1
    let h := G.get p.val.2
    (∃ c, isBoundedPairRepresentationValue m G g h c ∧
      after = resolvePairValue before p c) ∨
    (∃ (trace : List (DivisionState P G.length)) (q : Fin G.length → P) (r : P),
      isDivisionTraceValue m G (criticalPolynomialValue m g h) trace q r ∧
      ((r = 0 ∧ after = resolvePairValue before p q) ∨
        (r ≠ 0 ∧ after = adjoinRemainderValue m before p q r)))

end Specs.JointGeometry.Groebner
