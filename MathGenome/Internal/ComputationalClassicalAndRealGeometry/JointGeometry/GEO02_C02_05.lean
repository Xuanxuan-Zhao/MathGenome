import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_05_Update
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_01_Dickson
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_05
import Mathlib.Order.WellFounded

namespace JointGeometry.Groebner

open MvPolynomial Relation
open Specs.GEO02.Division
open Specs.JointGeometry.Groebner

universe u v

variable {n : ℕ} {K : Type u} [Field K]
local notation "P" => MvPolynomial (Fin n) K

private def IsMonomialIdeal (J : Ideal P) : Prop :=
  ∃ S : Set (Fin n →₀ ℕ), J = Ideal.span ((fun a => monomial a (1 : K)) '' S)

private theorem leaderIdeal_isMonomial (m : MonomialOrder.{0,v} (Fin n)) (G : List P) :
    IsMonomialIdeal (leadingMonomialIdealValue m G) := by
  refine ⟨Set.range (fun i : Fin G.length => m.degree (G.get i)), ?_⟩
  simp [leadingMonomialIdealValue, leadingMonomialValue, ← Set.range_comp, Function.comp_def]

private theorem monomialIdeal_reverse_wf :
    WellFounded (fun (A B : {J : Ideal P // IsMonomialIdeal J}) => B.val < A.val) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨chain, hchain⟩ => ?_⟩
  exact Dickson.noStrictMonoMonomialIdeals K n (fun i => (chain i).val)
    (fun i => (chain i).property) (strictMono_nat_of_lt_succ hchain)

theorem pairQueueTermination : Specs.JointGeometry.Groebner.pairQueueTermination.{u,v} := by
  intro n K _ m F
  let measureQueue (s : PairQueueState F) :
      {J : Ideal (MvPolynomial (Fin n) K) // IsMonomialIdeal J} × ℕ :=
    (⟨leadingMonomialIdealValue m s.entries, leaderIdeal_isMonomial m s.entries⟩, s.pending.card)
  let firstOrder : WellFoundedRelation {J : Ideal (MvPolynomial (Fin n) K) // IsMonomialIdeal J} :=
    ⟨fun A B => B.val < A.val, monomialIdeal_reverse_wf⟩
  apply Subrelation.wf (h₂ := ((Prod.lex firstOrder ⟨(· < ·), Nat.lt_wfRel.wf⟩).wf.onFun
    (f := measureQueue)))
  intro after before ⟨hv, hs⟩
  rcases (pairQueueStepCorrect m hv hs).2.2 with hgrow | ⟨heq, hcard⟩
  · exact Prod.Lex.left _ _ hgrow
  · apply Prod.lex_def.mpr
    exact Or.inr ⟨Subtype.ext (congrArg (leadingMonomialIdealValue m) heq), hcard⟩

private theorem boundedPairs_of_empty (m : MonomialOrder.{0,v} (Fin n))
    {F : List P} (s : PairQueueState F) (hv : isValidPairQueueValue m s) (he : s.pending = ∅) :
    ∀ i j : Fin s.entries.length, ∃ q,
      isBoundedPairRepresentationValue m s.entries (s.entries.get i) (s.entries.get j) q := by
  have oriented (i j : Fin s.entries.length) (hij : i < j) :
      ∃ q, isBoundedPairRepresentationValue m s.entries (s.entries.get i) (s.entries.get j) q := by
    let p : CriticalPair s.entries.length := ⟨(i, j), hij⟩
    cases hr : s.resolved p with
    | none =>
      have hp := (hv.2.1 p).mpr hr
      simp [he] at hp
    | some q => exact ⟨q, hv.2.2 p q hr⟩
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact oriented i j hij
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [criticalPolynomialValue]
    · simp
  · obtain ⟨q, hsum, hbound⟩ := oriented j i hji
    refine ⟨fun k => -q k, ?_, ?_⟩
    · calc
        criticalPolynomialValue m (s.entries.get i) (s.entries.get j) =
            -criticalPolynomialValue m (s.entries.get j) (s.entries.get i) :=
          m.sPolynomial_antisymm _ _
        _ = ∑ k, -q k * s.entries.get k := by
          rw [hsum]
          simp only [neg_mul, Finset.sum_neg_distrib]
    · intro k hk
      have hk' : q k * s.entries.get k ≠ 0 := by simpa [neg_mul] using hk
      simpa [neg_mul, m.degree_neg, sup_comm] using hbound k hk'

private theorem queueRun_invariant (m : MonomialOrder.{0,v} (Fin n)) {F : List P}
    {s : PairQueueState F}
    (h : ReflTransGen (pairQueueStepValue m) (initialPairQueueValue m F) s) :
    isValidPairQueueValue m s ∧ Ideal.span {g | g ∈ s.entries} = Ideal.span {g | g ∈ F} := by
  induction h with
  | refl => exact initialQueueCorrect m F
  | tail _ hs ih =>
      obtain ⟨hv, hspan, _⟩ := pairQueueStepCorrect m ih.1 hs
      exact ⟨hv, hspan.trans ih.2⟩

theorem pairQueueTerminalCorrect :
    Specs.JointGeometry.Groebner.pairQueueTerminalCorrect.{u,v} := by
  intro n K _ m F s hrun hempty
  obtain ⟨hv, hspan⟩ := queueRun_invariant m hrun
  refine ⟨hempty, hv, ?_⟩
  rw [← hspan]
  exact (buchberger_iff_boundedPairs m s.entries (fun i => (hv.1 i).1)).mpr
    (boundedPairs_of_empty m s hv hempty)

private theorem divisionQueueStep_is_step (m : MonomialOrder.{0,v} (Fin n))
    {F : List P} {before after : PairQueueState F}
    (h : divisionQueueStep m before after) : pairQueueStepValue m before after := by
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, hp, Or.inr hd⟩

private def pendingCandidate {k : ℕ} (pending : Finset (CriticalPair k)) (i j : Fin k) :
    Option {p // p ∈ pending} :=
  if h : i < j then
    let p : CriticalPair k := ⟨(i, j), h⟩
    if hp : p ∈ pending then some ⟨p, hp⟩ else none
  else none

private def firstPending {k : ℕ} (pending : Finset (CriticalPair k)) :
    Option {p // p ∈ pending} :=
  (List.finRange k).findSome? fun i =>
    (List.finRange k).findSome? (pendingCandidate pending i)

private theorem firstPending_empty {k : ℕ} {pending : Finset (CriticalPair k)}
    (he : firstPending pending = none) : pending = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have row := List.findSome?_eq_none_iff.mp he _ (List.mem_finRange p.val.1)
  have cell := List.findSome?_eq_none_iff.mp row _ (List.mem_finRange p.val.2)
  have hpair : (⟨(p.val.1, p.val.2), p.property⟩ : CriticalPair k) = p :=
    Subtype.ext (Prod.eta _)
  simp [pendingCandidate, p.property, hpair, hp] at cell

section Stored

variable {m : MonomialOrder.{0,v} (Fin n)} (E : EffectiveField K) (c : Comparison m)
variable (F : List (Stored E c.toStorageOrder))

private abbrev StoredQueue := StoredPairQueue m E c F.length

private abbrev QueueTail (s : StoredQueue E c F) :=
  {t : StoredQueue E c F //
    ReflTransGen (divisionQueueStep m) (s.denote (F := F)) (t.denote (F := F)) ∧
    (t.denote (F := F)).pending = ∅}

private def runQueue (s : StoredQueue E c F) (hv : isValidPairQueueValue m (s.denote (F := F))) :
    QueueTail E c F s :=
  let wf := (pairQueueTermination m (F.map (Specs.GEO02.Division.denote (E := E)))).onFun
    (f := fun t : StoredQueue E c F => t.denote (F := F))
  wf.fix (C := fun t => isValidPairQueueValue m (t.denote (F := F)) → QueueTail E c F t)
    (fun before recur hvalid =>
      match he : firstPending before.pending with
      | none =>
          ⟨before, ReflTransGen.refl, by
            simp only [StoredPairQueue.denote, firstPending_empty he, Finset.map_empty]
            rfl⟩
      | some ⟨p, hp⟩ => by
          let A := CodedQueue.algorithms E c
          let after := A.dividePair F before p hp hvalid
          have hd : divisionQueueStep m (before.denote (F := F)) (after.denote (F := F)) := by
            obtain ⟨hmem, hdivision⟩ := A.divide_correct F before p hp hvalid
            exact ⟨_, hmem, hdivision⟩
          have hs := divisionQueueStep_is_step m hd
          let out := recur after ⟨hvalid, hs⟩ (pairQueueStepCorrect m hvalid hs).1
          exact ⟨out.val, (ReflTransGen.single hd).trans out.property.1, out.property.2⟩) s hv

/-- Run the certified algorithm by dividing the critical polynomial at each pending pair. -/
def buchberger :
    {s : StoredQueue E c F //
      ReflTransGen (divisionQueueStep m)
        (initialPairQueueValue m (F.map (Specs.GEO02.Division.denote (E := E))))
        (s.denote (F := F)) ∧ finishedPairQueue m (s.denote (F := F))} := by
  let A := CodedQueue.algorithms E c
  have hinit := A.init_correct F
  have hv : isValidPairQueueValue m ((A.init F).denote (F := F)) := by
    rw [hinit]
    exact (initialQueueCorrect m _).1
  let out := runQueue E c F (A.init F) hv
  have hrun : ReflTransGen (divisionQueueStep m)
      (initialPairQueueValue m (F.map (Specs.GEO02.Division.denote (E := E))))
      (out.val.denote (F := F)) :=
    Eq.mp (congrArg (fun t => ReflTransGen (divisionQueueStep m) t
      (out.val.denote (F := F))) hinit) out.property.1
  exact ⟨out.val, hrun, pairQueueTerminalCorrect m _ _
    (ReflTransGen.mono (fun _ _ => divisionQueueStep_is_step m) _ _ hrun) out.property.2⟩

end Stored

theorem effectiveBuchberger : Specs.JointGeometry.Groebner.effectiveBuchberger.{u,v} :=
  fun _ E c => ⟨buchberger E c⟩

end JointGeometry.Groebner
