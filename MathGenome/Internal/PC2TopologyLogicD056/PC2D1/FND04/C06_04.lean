import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion

namespace PC2D1.FND04.Negative
open FirstOrder FOL Deductions
universe u v
variable {L : Language.{u,v}} {e k : Bool} {A B C D : Formula L e}

abbrev translation := @translate

theorem free (A : Formula L e) : (translate A).fv = A.fv := by
  induction A <;> simp_all [translate, Formula.neg, Formula.fv]

private theorem binder (A : Formula L e) (x : Nat) (σ : Nat → Term L) :
    (translate A).binderName x σ = A.binderName x σ := by
  unfold Formula.binderName
  rw [free]

theorem substitution (A : Formula L e) (σ : Nat → Term L) :
    translate (A.subst σ) = (translate A).subst σ := by
  induction A generalizing σ <;>
    simp [translate, Formula.subst, Formula.neg, binder, *]

theorem alphaCode (A : Formula L e) (s : List Nat) :
    (translate A).alphaCode s = translate (A.alphaCode s) := by
  induction A generalizing s <;> simp [translate, Formula.alphaCode, Formula.neg, *]

theorem alpha (h : A.Alpha B) : (translate A).Alpha (translate B) := by
  unfold Formula.Alpha at *
  rw [alphaCode, alphaCode, h]

private theorem selfInst (A : Formula L e) (x : Nat) :
    A.inst x (.var x) = A := by
  unfold Formula.inst single
  rw [Function.update_eq_self, SubProof.identity]

private def Arrow (k : Bool) (A B : Formula L e) :=
  Nonempty (Deduction k [] (A.imp B))

private theorem liftArrow (h : Arrow k A B) (Γ : Context L e) (hd : Distinct Γ) :
    ∃ p, Checks k Γ p (A.imp B) := by
  obtain ⟨⟨p,hp⟩⟩ := h
  obtain ⟨_,_,t⟩ := Insertion.weakening hp hd (by simp) 0
  exact ⟨_,t.2⟩

private theorem introArrow (h : ∃ p, Checks k [(0,A)] p B) : Arrow k A B := by
  obtain ⟨p,hp⟩ := h
  exact ⟨⟨_, List.nodup_nil, .lam (by simp [Available]) hp⟩⟩

private theorem negStable (A : Formula L e) : Arrow false A.neg.neg.neg A.neg := by
  apply introArrow
  exact ⟨_, .lam (i := 1) (by simp [Available])
    (.app (.hyp (.tail _ (.head _)))
      (.lam (i := 2) (by simp [Available])
        (.app (.hyp (.head _)) (.hyp (.tail _ (.head _))))) )⟩

private theorem botStable : Arrow false (Formula.bot (L := L) (e := e)).neg.neg .bot := by
  apply introArrow
  exact ⟨_, .app (.hyp (.head _)) (.lam (i := 1) (by simp [Available]) (.hyp (.head _)))⟩

private theorem conjStable (h : Arrow false A.neg.neg A) (g : Arrow false B.neg.neg B) :
    Arrow false (A.conj B).neg.neg (A.conj B) := by
  apply introArrow
  obtain ⟨_,ha⟩ := liftArrow h [(0,(A.conj B).neg.neg)] (by simp [Distinct])
  obtain ⟨_,hb⟩ := liftArrow g [(0,(A.conj B).neg.neg)] (by simp [Distinct])
  exact ⟨_, .pair
    (.app ha (.lam (i := 1) (by simp [Available])
      (.app (.hyp (.tail _ (.head _))) (.lam (i := 2) (by simp [Available])
        (.app (.hyp (.tail _ (.head _))) (.fst (.hyp (.head _))))))))
    (.app hb (.lam (i := 1) (by simp [Available])
      (.app (.hyp (.tail _ (.head _))) (.lam (i := 2) (by simp [Available])
        (.app (.hyp (.tail _ (.head _))) (.snd (.hyp (.head _))))))))⟩

private theorem impStable (A : Formula L e) (g : Arrow false B.neg.neg B) :
    Arrow false (A.imp B).neg.neg (A.imp B) := by
  apply introArrow
  obtain ⟨_,hb⟩ := liftArrow g [(1,A),(0,(A.imp B).neg.neg)] (by simp [Distinct])
  exact ⟨_, .lam (i := 1) (by simp [Available]) (.app hb
    (.lam (i := 2) (by simp [Available])
      (.app (.hyp (.tail _ (.tail _ (.head _)))) (.lam (i := 3) (by simp [Available])
        (.app (.hyp (.tail _ (.head _)))
          (.app (.hyp (.head _)) (.hyp (.tail _ (.tail _ (.head _))))))))) )⟩

private theorem specializeSelf {Γ : Context L e} {p x}
    (h : Checks k Γ p (.all x A)) :
    Checks k Γ (.spec p (.var x)) A := by
  simpa only [selfInst] using Checks.spec (.var x) h

private theorem genSelf {Γ : Context L e} {p x}
    (hf : Fresh x Γ) (h : Checks k Γ p A) :
    Checks k Γ (.gen x A x p) (.all x A) :=
  .gen hf (by simp [Formula.fv]) (by rwa [selfInst])

private theorem allStable (x : Nat) (g : Arrow false A.neg.neg A) :
    Arrow false (Formula.all x A).neg.neg (.all x A) := by
  apply introArrow
  obtain ⟨_,ha⟩ := liftArrow g [(0,(Formula.all x A).neg.neg)] (by simp [Distinct])
  exact ⟨_, genSelf (by simp [Fresh, Formula.neg, Formula.fv]) (
    .app ha (.lam (i := 1) (by simp [Available])
    (.app (.hyp (.tail _ (.head _))) (.lam (i := 2) (by simp [Available])
      (.app (.hyp (.tail _ (.head _))) (specializeSelf (.hyp (.head _))))))))⟩

theorem stability (A : Formula L e) :
    Nonempty (Deduction false [] ((translate A).neg.neg.imp (translate A))) := by
  change Arrow false (translate A).neg.neg (translate A)
  induction A with
  | bot => exact botStable
  | atom | equal | disj | ex => exact negStable _
  | conj _ _ h g => exact conjStable h g
  | imp _ _ _ g => exact impStable _ g
  | all x _ h => exact allStable x h

private theorem compose (h : Arrow true A B) (g : Arrow true B C) : Arrow true A C := by
  apply introArrow
  obtain ⟨_,f⟩ := liftArrow h [(0,A)] (by simp [Distinct])
  obtain ⟨_,j⟩ := liftArrow g [(0,A)] (by simp [Distinct])
  exact ⟨_, .app j (.app f (.hyp (.head _)))⟩

private theorem dn (A : Formula L e) : Arrow true A A.neg.neg ∧ Arrow true A.neg.neg A := by
  constructor <;> apply introArrow
  · exact ⟨_, .lam (i := 1) (by simp [Available])
      (.app (.hyp (.head _)) (.hyp (.tail _ (.head _))))⟩
  · exact ⟨_, .raa (i := 1) rfl (by simp [Available])
      (.app (.hyp (.tail _ (.head _))) (.hyp (.head _)))⟩

private theorem mapConj (h : Arrow true A C) (g : Arrow true B D) :
    Arrow true (A.conj B) (C.conj D) := by
  apply introArrow
  obtain ⟨_,f⟩ := liftArrow h [(0,A.conj B)] (by simp [Distinct])
  obtain ⟨_,j⟩ := liftArrow g [(0,A.conj B)] (by simp [Distinct])
  exact ⟨_, .pair (.app f (.fst (.hyp (.head _)))) (.app j (.snd (.hyp (.head _))))⟩

private theorem mapImp (h : Arrow true C A) (g : Arrow true B D) :
    Arrow true (A.imp B) (C.imp D) := by
  apply introArrow
  obtain ⟨_,f⟩ := liftArrow h [(1,C),(0,A.imp B)] (by simp [Distinct])
  obtain ⟨_,j⟩ := liftArrow g [(1,C),(0,A.imp B)] (by simp [Distinct])
  exact ⟨_, .lam (i := 1) (by simp [Available])
    (.app j (.app (.hyp (.tail _ (.head _))) (.app f (.hyp (.head _)))))⟩

private theorem mapDisj (h : Arrow true A C) (g : Arrow true B D) :
    Arrow true (A.disj B) (C.disj D) := by
  apply introArrow
  obtain ⟨_,f⟩ := liftArrow h [(1,A),(0,A.disj B)] (by simp [Distinct])
  obtain ⟨_,j⟩ := liftArrow g [(1,B),(0,A.disj B)] (by simp [Distinct])
  exact ⟨_, .split (i := 1) (j := 1) (.hyp (.head _))
    (by simp [Available]) (.inl (.app f (.hyp (.head _))))
    (by simp [Available]) (.inr (.app j (.hyp (.head _))))⟩

private theorem mapAll (x : Nat) (h : Arrow true A B) :
    Arrow true (.all x A) (.all x B) := by
  apply introArrow
  obtain ⟨_,f⟩ := liftArrow h [(0,Formula.all x A)] (by simp [Distinct])
  exact ⟨_, genSelf (by simp [Fresh, Formula.fv])
    (.app f (specializeSelf (.hyp (.head _))))⟩

private theorem mapEx (x : Nat) (h : Arrow true A B) :
    Arrow true (.ex x A) (.ex x B) := by
  apply introArrow
  obtain ⟨p,f⟩ := liftArrow h [(1,A),(0,Formula.ex x A)] (by simp [Distinct])
  have body : Checks true [(1,A.inst x (.var x)),(0,Formula.ex x A)]
      (.pack x B (.var x) (.app p (.hyp 1))) (.ex x B) := by
    rw [selfInst]
    apply Checks.pack
    rw [selfInst]
    exact .app f (.hyp (.head _))
  exact ⟨_, .unpack (a := x) (i := 1) (.hyp (.head _))
    (by simp [Fresh, Formula.fv]) (by simp [Formula.fv]) (by simp [Formula.fv])
    (by simp [Available]) body⟩

theorem recovery (A : Formula L e) :
    Nonempty (Deduction true [] (A.imp (translate A))) ∧
    Nonempty (Deduction true [] ((translate A).imp A)) := by
  change Arrow true A (translate A) ∧ Arrow true (translate A) A
  induction A with
  | atom | equal => exact dn _
  | bot =>
    constructor <;> apply introArrow <;> exact ⟨_, .hyp (.head _)⟩
  | conj _ _ h g => exact ⟨mapConj h.1 g.1, mapConj h.2 g.2⟩
  | imp _ _ h g => exact ⟨mapImp h.2 g.1, mapImp h.1 g.2⟩
  | disj _ _ h g =>
    exact ⟨compose (mapDisj h.1 g.1) (dn _).1, compose (dn _).2 (mapDisj h.2 g.2)⟩
  | all x _ h => exact ⟨mapAll x h.1, mapAll x h.2⟩
  | ex x _ h =>
    exact ⟨compose (mapEx x h.1) (dn _).1, compose (dn _).2 (mapEx x h.2)⟩

end PC2D1.FND04.Negative
