import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Expansion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BooleanLK
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_03
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.Herbrand
open FirstOrder FOL Sequents Expansion BooleanLK Structural
open Deductions (Derives)
open private Expansion.traverse Uses Flat Result from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Expansion
open private allowK from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_02
universe u v
variable {L : Language.{u,v}} {F A : Pure L} {I S : Finset Nat} {l : List (Pure L)}

private theorem visible {x : Nat} {t : Term L} (h : A.fv.erase x ⊆ S)
    (g : t.varFinset ⊆ S) : (A.inst x t).fv ⊆ S := by
  intro y m
  obtain ⟨z,hz,v⟩ := (SubProof.free _ _ _).mp m
  by_cases e : z = x
  · subst z
    exact g (by simpa [single] using v)
  have : y = z := by simpa [single, e] using v
  subst y
  exact h (Finset.mem_erase.mpr ⟨e,hz⟩)

private theorem stock (d : Ordered F I l S) : ∀ B ∈ l, B.fv ⊆ S := by
  induction d with
  | start c _ => simp [c]
  | ex _ m _ g ih =>
    rw [List.forall_mem_cons]
    exact ⟨visible (ih _ m) g, ih⟩
  | all _ m b _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨visible (Finset.Subset.trans (ih _ m) (Finset.subset_insert ..)) (by simp),
      fun B n => Finset.Subset.trans (ih B n) (Finset.subset_insert ..)⟩

private theorem flat (B : Pure L) : qf B = true → QF B := by
  induction B with
  | equal e => cases e
  | _ => simp_all [qf, QF]

variable [DecidableEq (Pure L)]

private theorem boolProof (l : List (Pure L)) :
    Nonempty (LKFree ∅ (completed l)) ↔ Success l := by
  rw [derivable_iff_valid ∅ (completed l) (by simp) (fun B m => flat B (Finset.mem_filter.mp m).2)]
  refine ⟨fun v => ⟨?_,v⟩, And.right⟩
  obtain ⟨B,m,_⟩ := v (fun _ => false) (by simp)
  exact ⟨B,m⟩

private theorem replay (d : Ordered F I l S) (p : LKFree ∅ l.toFinset) :
    Nonempty (LKFree ∅ {F}) := by
  induction d with
  | start => exact ⟨by simpa using p⟩
  | ex _ m t _ ih =>
    rw [List.toFinset_cons] at p
    exact ih (.exR (List.mem_toFinset.mpr m) t p)
  | all d m b fr ih =>
    rw [List.toFinset_cons] at p
    apply ih
    refine .allR (List.mem_toFinset.mpr m) b ?_ p
    intro bad
    rcases Finset.mem_union.mp bad with bad | bad
    · simp [params] at bad
    obtain ⟨B,m,g⟩ := Finset.mem_biUnion.mp bad
    have n := List.mem_toFinset.mp m
    exact fr (stock d B n g)

private theorem reading (F : Pure L) :
    Derives true ∅ F ↔ Nonempty (LKFree ∅ {F}) := by
  have r : Nonempty (LK true ∅ {F}) ↔ Derives true ∅ F := by
    simpa [ReadSequent.disjunction] using C01_02.lk ∅ {F} [F] (by simp)
  rw [← r]
  exact ⟨fun ⟨p⟩ => (CutElim.eliminateK p).elim fun q _ => ⟨q⟩,
    fun ⟨p⟩ => allowK p⟩

theorem ordered (c : F.fv = ∅) (h : Prenex F) : Derives true ∅ F ↔
    ∃ I l S, Nonempty (Ordered F I l S) ∧ Success l := by
  rw [reading]
  constructor
  · rintro ⟨p⟩
    obtain ⟨I,l,S,d,q⟩ := Expansion.extract c h p
    exact ⟨I,l,S,d,(boolProof l).mp q⟩
  · rintro ⟨I,l,S,⟨d⟩,s⟩
    obtain ⟨p⟩ := (boolProof l).mpr s
    obtain ⟨q,_⟩ := weakenK p ∅ (Finset.empty_subset ∅)
      (show completed l ⊆ l.toFinset from Finset.filter_subset ..)
    exact replay d q


private theorem seeded (c : F.fv = ∅) (h : Prenex F) (p : LKFree ∅ {F})
    (t : Term L) (ht : t.varFinset ⊆ I) :
    ∃ l S, Nonempty (Ordered F I l S) ∧ Success l := by
  let σ : Nat → Term L := fun _ => t
  have g : Flat (∅ : Context L) := by intro A m; simp at m
  have left : Covers σ ∅ ∅ := by intro A m; simp at m
  have right : Covers σ {F} (∅ ∪ [F].toFinset) := by
    intro B m
    obtain rfl := Finset.mem_singleton.mp m
    have e := SubProof.congruence B B σ Language.Term.var rfl (by simp [c])
    rw [SubProof.identity] at e
    exact ⟨B,by simp,e⟩
  have w : Uses σ I := fun _ => ht
  obtain ⟨k,T,d,_,_,f⟩ := Expansion.traverse p (.start c h) w g g left right
  exact ⟨k,T,d,(boolProof k).mp (f _ (Finset.empty_subset _) (Finset.Subset.refl _))⟩

section
omit [DecidableEq (Pure L)]
variable {C : Type}

private theorem pre (h : Existential F) : Prenex F := by
  induction F <;> simp_all [Existential, Prenex, qf]

private theorem stays (σ : Nat → Term L) (h : Existential A) : Existential (A.subst σ) := by
  induction A generalizing σ <;> simp_all [Existential, Formula.subst, qf, qf_subst]

private theorem onlyEx (d : Ordered F I l S) (h : Existential F) :
    S = I ∧ ∀ B ∈ l, Existential B := by
  induction d with
  | start => simp [h]
  | all _ m _ _ ih => simpa [Existential,qf] using ih.2 _ m
  | ex _ m _ _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨ih.1, stays _ (by simpa [Existential] using ih.2 _ m), ih.2⟩

private theorem decode (stockC : ∀ i ∈ I, i = 0 ∧ Nonempty C)
    (t : Term L) (ht : t.varFinset ⊆ I) :
    ∃ r : L.Term C, r.relabel (fun _ => (0 : Nat)) = t := by
  induction t with
  | var i =>
    obtain ⟨rfl,⟨c⟩⟩ := stockC i (ht (by simp))
    exact ⟨.var c,rfl⟩
  | func f ts ih =>
    have a := fun i => ih i (by
      intro j m
      exact ht (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩))
    choose rs e using a
    exact ⟨.func f rs, by simp [e]⟩

private theorem convertList (d : Ordered F I l S) (h : Existential F)
    (stockC : ∀ i ∈ I, i = 0 ∧ Nonempty C) : Nonempty (Ground C F l) := by
  induction d with
  | start c _ => exact ⟨.start c h⟩
  | all d m _ _ _ => simpa [Existential,qf] using (onlyEx d h).2 _ m
  | ex d m t a ih =>
    rw [(onlyEx d h).1] at a
    obtain ⟨r,e⟩ := decode stockC t a
    rw [← e]
    exact ⟨.ex ih.some m r⟩

private theorem printed (t : L.Term C) :
    (t.relabel fun _ => (0 : Nat)).varFinset ⊆ {0} := by
  induction t with
  | var => simp
  | func _ _ ih =>
    intro j m
    obtain ⟨i,_,z⟩ := Finset.mem_biUnion.mp m
    exact ih i z

private theorem forget (d : Ground C F l) : Nonempty (Ordered F {0} l {0}) := by
  induction d with
  | start c h => exact ⟨.start c (pre h)⟩
  | ex _ m t ih => exact ⟨.ex ih.some m _ (printed t)⟩
end

private theorem grounding {C : Type} (c : F.fv = ∅) (h : Existential F)
    (stockC : ∀ i ∈ I, i = 0 ∧ Nonempty C) (t : Term L) (ht : t.varFinset ⊆ I) :
    Derives true ∅ F ↔ GroundSuccess C F := by
  constructor
  · intro proof
    obtain ⟨l,S,⟨d⟩,v⟩ := seeded c (pre h) ((reading F).mp proof).some t ht
    exact ⟨l,convertList d h stockC,v⟩
  · rintro ⟨l,⟨d⟩,v⟩
    exact (ordered c (pre h)).mpr ⟨{0},l,{0},forget d,v⟩

omit [DecidableEq (Pure L)] in
private theorem closedTerm (t : L.Term Empty) :
    (t.relabel fun _ => (0 : Nat)).varFinset ⊆ ∅ := by
  induction t with
  | var i => cases i
  | func _ _ ih =>
    intro j m
    obtain ⟨i,_,z⟩ := Finset.mem_biUnion.mp m
    exact ih i z

theorem ground (c : F.fv = ∅) (h : Existential F) (t : Nonempty (L.Term Empty)) :
    Derives true ∅ F ↔ GroundSuccess Empty F :=
  grounding (I := ∅) c h (by simp) _ (closedTerm t.some)

theorem adjoin (c : F.fv = ∅) (h : Existential F) :
    Derives true ∅ F ↔ GroundSuccess Unit F :=
  grounding (I := {0}) c h (by simp; exact ⟨()⟩) (.var 0) (by simp)

end PC2D1.FND04.Herbrand
