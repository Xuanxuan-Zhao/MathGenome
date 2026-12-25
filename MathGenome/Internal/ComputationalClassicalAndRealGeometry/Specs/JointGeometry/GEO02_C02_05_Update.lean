import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_QueueDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_02

namespace Specs.JointGeometry.Groebner

open MvPolynomial Specs.GEO02.Division
open _root_.JointGeometry (EffectiveField)
open _root_.JointGeometry.Groebner (DivisionState)
universe u v

variable {n : ℕ} {K : Type u} [Field K]
local notation "P" => MvPolynomial (Fin n) K

def initialQueueCorrect : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (F : List (MvPolynomial (Fin n) K)),
    isValidPairQueueValue m (initialPairQueueValue m F) ∧
    Ideal.span {g | g ∈ (initialPairQueueValue m F).entries} = Ideal.span {g | g ∈ F}

def pairQueueStepCorrect : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    {F : List (MvPolynomial (Fin n) K)} {before after : PairQueueState F},
    isValidPairQueueValue m before → pairQueueStepValue m before after →
    isValidPairQueueValue m after ∧
    Ideal.span {g | g ∈ after.entries} = Ideal.span {g | g ∈ before.entries} ∧
    (leadingMonomialIdealValue m before.entries < leadingMonomialIdealValue m after.entries ∨
      (after.entries = before.entries ∧ after.pending.card < before.pending.card))

/-- Finite representations of the queue state, including both kinds of coefficient vectors. -/
structure StoredPairQueue (m : MonomialOrder.{0,v} (Fin n)) (E : EffectiveField K)
    (c : Comparison m) (inputLength : ℕ) where
  entries : List (Stored E c.toStorageOrder)
  inputCoeffs : Fin entries.length → Fin inputLength → Stored E c.toStorageOrder
  pending : Finset (CriticalPair entries.length)
  resolved : CriticalPair entries.length → Option (Fin entries.length → Stored E c.toStorageOrder)

/-- Reindex the pair along an equality of the lengths. -/
def castCriticalPair {a b : ℕ} (h : a = b) (p : CriticalPair a) : CriticalPair b :=
  h ▸ p

noncomputable def StoredPairQueue.denote {m : MonomialOrder.{0,v} (Fin n)} {E : EffectiveField K}
    {c : Comparison m} {F : List (Stored E c.toStorageOrder)}
    (s : StoredPairQueue m E c F.length) :
    PairQueueState (F.map (Specs.GEO02.Division.denote (E := E))) :=
  let value := Specs.GEO02.Division.denote (E := E) (o := c.toStorageOrder)
  let h : (s.entries.map value).length = s.entries.length := List.length_map _
  { entries := s.entries.map value
    inputCoeffs := fun i j => value (s.inputCoeffs (i.cast h) (j.cast (List.length_map _)))
    pending := s.pending.map ⟨castCriticalPair h.symm, by
      intro p q hp
      have hi (a b : ℕ) (e : a = b) : Function.Injective (castCriticalPair e) := by
        cases e
        exact fun _ _ he => he
      exact hi _ _ _ hp⟩
    resolved := fun p => (s.resolved (castCriticalPair h p)).map (fun q i => value (q (i.cast h))) }

/-- The division-only branch. Keeping it separate allows the main algorithm to run
without using either shortcut. -/
def divisionAtPair (m : MonomialOrder.{0,v} (Fin n)) {F : List P}
    (before after : PairQueueState F) (p : CriticalPair before.entries.length) : Prop :=
    let G := before.entries
    ∃ (states : List (DivisionState P G.length)) (q : Fin G.length → P) (r : P),
      isDivisionTraceValue m G
        (criticalPolynomialValue m (G.get p.val.1) (G.get p.val.2)) states q r ∧
      ((r = 0 ∧ after = resolvePairValue before p q) ∨
        (r ≠ 0 ∧ after = adjoinRemainderValue m before p q r))

structure PairQueueAlgorithms (m : MonomialOrder.{0,v} (Fin n)) (E : EffectiveField K)
    (c : Comparison m) where
  init : (F : List (Stored E c.toStorageOrder)) → StoredPairQueue m E c F.length
  dividePair : (F : List (Stored E c.toStorageOrder)) →
    (s : StoredPairQueue m E c F.length) → (p : CriticalPair s.entries.length) → p ∈ s.pending →
    isValidPairQueueValue m (s.denote (F := F)) → StoredPairQueue m E c F.length
  resolve : (F : List (Stored E c.toStorageOrder)) →
    (s : StoredPairQueue m E c F.length) → CriticalPair s.entries.length →
    (Fin s.entries.length → Stored E c.toStorageOrder) → StoredPairQueue m E c F.length
  init_correct : ∀ F, (init F).denote (F := F) =
    initialPairQueueValue m (F.map Specs.GEO02.Division.denote)
  divide_correct : ∀ F s p hp hs,
    let before := s.denote (F := F)
    let t := castCriticalPair (List.length_map Specs.GEO02.Division.denote (as := s.entries)).symm p
    t ∈ before.pending ∧ divisionAtPair m before ((dividePair F s p hp hs).denote (F := F)) t
  resolve_correct : ∀ F s p q,
    (resolve F s p q).denote (F := F) =
      resolvePairValue (s.denote (F := F))
        (castCriticalPair (List.length_map _).symm p)
        (fun i => Specs.GEO02.Division.denote (q (i.cast (List.length_map _))))

def effectivePairQueueUpdate : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (E : EffectiveField K) (c : Comparison m), Nonempty (PairQueueAlgorithms m E c)

end Specs.JointGeometry.Groebner
