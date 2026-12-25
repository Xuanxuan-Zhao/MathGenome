import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_05_Update
import Mathlib.Logic.Relation

namespace Specs.JointGeometry.Groebner

open Specs.GEO02.Division
open _root_.JointGeometry (EffectiveField)

universe u v

variable {n : ℕ} {K : Type u} [Field K]
local notation "P" => MvPolynomial (Fin n) K

/-- The execution that processes pending pairs by ordered division at every step. -/
def divisionQueueStep (m : MonomialOrder.{0,v} (Fin n)) {F : List P}
    (before after : PairQueueState F) : Prop :=
  ∃ p ∈ before.pending, divisionAtPair m before after p

/-- Validity records the input vectors and verifies the bounded pair certificates.
An empty pending set means those certificates are present for every oriented pair. -/
def finishedPairQueue (m : MonomialOrder.{0,v} (Fin n)) {F : List P}
    (s : PairQueueState F) : Prop :=
  s.pending = ∅ ∧ isValidPairQueueValue m s ∧
    isGroebnerBasisValue m (Ideal.span {g | g ∈ F}) s.entries

/-- Every sequence of valid processing steps terminates, with or without shortcuts. -/
def pairQueueTermination : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n)) (F : List (MvPolynomial (Fin n) K)),
    WellFounded (fun after before : PairQueueState F =>
      isValidPairQueueValue m before ∧ pairQueueStepValue m before after)

/-- A terminal run from the normalized input returns a certified Gröbner basis.
The admissible steps include both division and resolution by a checked identity. -/
def pairQueueTerminalCorrect : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (F : List (MvPolynomial (Fin n) K)) (s : PairQueueState F),
    Relation.ReflTransGen (pairQueueStepValue m) (initialPairQueueValue m F) s →
    s.pending = ∅ → finishedPairQueue m s

/-- The division-only algorithm takes stored generators and comparison access.
Its returned stored state contains the basis and both families of coefficients. -/
def effectiveBuchberger : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (E : EffectiveField K) (c : Comparison m),
    Nonempty ((F : List (Stored E c.toStorageOrder)) →
      { s : StoredPairQueue m E c F.length //
        Relation.ReflTransGen (divisionQueueStep m)
          (initialPairQueueValue m (F.map (Specs.GEO02.Division.denote (E := E))))
          (s.denote (F := F)) ∧
        finishedPairQueue m (s.denote (F := F)) })

end Specs.JointGeometry.Groebner
