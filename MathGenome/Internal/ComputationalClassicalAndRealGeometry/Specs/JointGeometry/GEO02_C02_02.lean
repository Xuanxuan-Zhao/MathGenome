import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_DivisionDescent

/-! Executable ordered division and its finite certificate checks. -/

namespace Specs.GEO02.Division

open _root_.JointGeometry
open _root_.Specs.JointGeometry.Groebner
open _root_.JointGeometry.Groebner (DivisionState)
open scoped BigOperators
universe u v

variable {n : ℕ} {K : Type u} [Field K]
local notation "P" => MvPolynomial (Fin n) K

/-- The storage comparison is supplied for the chosen monomial order. -/
structure Comparison (m : MonomialOrder.{0, v} (Fin n)) extends StorageOrder n where
  exact_lt : ∀ a b, less a b = true ↔
    m.toSyn (Exponent.toFinsupp a) < m.toSyn (Exponent.toFinsupp b)

abbrev Stored (E : EffectiveField K) (o : StorageOrder n) :=
  {s : SparseStorage n // s.Valid E.toScalarCoding o}

noncomputable def denote {E : EffectiveField K} {o : StorageOrder n} (s : Stored E o) : P :=
  s.val.denote E.toScalarCoding

noncomputable def denoteState {E : EffectiveField K} {o : StorageOrder n}
    (G : List (Stored E o)) (a : DivisionState (Stored E o) G.length) :
    DivisionState P (G.map denote).length :=
  ⟨denote a.pending, fun i => denote (a.quotients (i.cast (List.length_map _))),
    denote a.remainder⟩

def outputCorrect (m : MonomialOrder.{0, v} (Fin n)) (G : List P) (f : P)
    (q : Fin G.length → P) (r : P) : Prop :=
  f = (∑ i, q i * G.get i) + r ∧ hasIndivisibleSupportValue m G r ∧
    (f ≠ 0 → (∀ i, q i * G.get i ≠ 0 →
      m.toSyn (m.degree (q i * G.get i)) ≤ m.toSyn (m.degree f)) ∧
      (r ≠ 0 → m.toSyn (m.degree r) ≤ m.toSyn (m.degree f)))

def orderedDivision : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (G : List (MvPolynomial (Fin n) K)) (f : (MvPolynomial (Fin n) K)), (∀ g ∈ G, g ≠ 0) →
    ∃ (states : List (DivisionState (MvPolynomial (Fin n) K) G.length)) (q : Fin G.length → (MvPolynomial (Fin n) K)) (r : (MvPolynomial (Fin n) K)), isDivisionTraceValue m G f states q r ∧ outputCorrect m G f q r

structure DivisionAlgorithms (m : MonomialOrder.{0, v} (Fin n)) (E : EffectiveField K)
    (c : Comparison m) where
  step : (G : List (Stored E c.toStorageOrder)) →
    DivisionState (Stored E c.toStorageOrder) G.length →
    Option (DivisionState (Stored E c.toStorageOrder) G.length)
  checkStep : (G : List (Stored E c.toStorageOrder)) →
    DivisionState (Stored E c.toStorageOrder) G.length →
    DivisionState (Stored E c.toStorageOrder) G.length → Bool
  checkOutput : (G : List (Stored E c.toStorageOrder)) → Stored E c.toStorageOrder →
    (Fin G.length → Stored E c.toStorageOrder) → Stored E c.toStorageOrder → Bool
  checkTrace : (G : List (Stored E c.toStorageOrder)) → Stored E c.toStorageOrder →
    List (DivisionState (Stored E c.toStorageOrder) G.length) →
    (Fin G.length → Stored E c.toStorageOrder) → Stored E c.toStorageOrder → Bool
  divide : (G : List (Stored E c.toStorageOrder)) → Stored E c.toStorageOrder →
    (∀ g ∈ G, denote g ≠ 0) →
    List (DivisionState (Stored E c.toStorageOrder) G.length) ×
      (Fin G.length → Stored E c.toStorageOrder) × Stored E c.toStorageOrder
  step_terminal : ∀ G a, step G a = none ↔ denote a.pending = 0
  step_sound : ∀ G a b, (∀ g ∈ G, denote g ≠ 0) → step G a = some b →
    divisionStepValue m (G.map denote)
      (denoteState G a)
      (denoteState G b)
  step_check : ∀ G a b, (∀ g ∈ G, denote g ≠ 0) →
    (checkStep G a b = true ↔ divisionStepValue m (G.map denote)
      (denoteState G a)
      (denoteState G b))
  output_check : ∀ G f q r, (∀ g ∈ G, denote g ≠ 0) →
    (checkOutput G f q r = true ↔ outputCorrect m (G.map denote) (denote f)
      (fun i => denote (q (i.cast (List.length_map _)))) (denote r))
  trace_check : ∀ G f states q r,
    (checkTrace G f states q r = true ↔ isDivisionTraceValue m (G.map denote) (denote f)
      (states.map (denoteState G))
      (fun i => denote (q (i.cast (List.length_map _)))) (denote r))
  divide_correct : ∀ G f hG,
    let (states, q, r) := divide G f hG
    checkTrace G f states q r = true ∧ checkOutput G f q r = true

def effectiveDivision : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (E : EffectiveField K) (c : Comparison m), Nonempty (DivisionAlgorithms m E c)

end Specs.GEO02.Division
