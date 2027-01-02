import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSingletonRamsey
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMGraphs

namespace PC2D1.FND05.RMSingletonRamsey
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open Arithmetic (numeral)
local notation "D" => Derives RCA0
noncomputable section

variable (w : World)

private theorem numeralEval (ρ : Env w) (k : Nat) :
    E w ρ (numeral k) = (k : w.Num) := by
  induction k with
  | zero => simp [numeral]
  | succ k ih => simp [numeral,ih]

/-- Only the external number of bounds is used for induction. -/
private theorem commonBound (R : w.Num → w.Num → Prop) (k : Nat)
    (h : ∀ i : w.Num, i < k → ∃ b, ∀ x, b < x → ¬ R x i) :
    ∃ b, ∀ x, b < x → ∀ i : w.Num, i < k → ¬ R x i := by
  induction k with
  | zero =>
    refine ⟨0,fun _ _ i hi => ?_⟩
    rw [Nat.cast_zero] at hi
    exact ((w.nn i).not_gt hi).elim
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    have l := (w.discrete (k : w.Num) (k+1)).mp le_rfl
    obtain ⟨b,hb⟩ := ih (fun i e => h i (e.trans l))
    obtain ⟨c,hc⟩ := h k l
    refine ⟨max b c,fun x hx i hi => ?_⟩
    rcases below w hi with e|rfl
    · exact hb x ((le_max_left ..).trans_lt hx) i e
    · exact hc x ((le_max_right ..).trans_lt hx)

private theorem largeClass (R : w.Num → w.Num → Prop) (k : Nat)
    (h : ∀ x, ∃ i : w.Num, i < k ∧ R x i) :
    ∃ i : w.Num, i < k ∧ ∀ b, ∃ x, b < x ∧ R x i := by
  by_contra! bad
  obtain ⟨b,hb⟩ := commonBound w R k bad
  obtain ⟨i,hi,e⟩ := h (b+1)
  exact hb _ ((w.discrete ..).mp le_rfl) i hi e

private theorem classExists : D (.exSet 1 classSet) := by
  have d : Delta0 edge := .mem ..
  have m : deltaInstance 0 1 edge edge.neg ∈ RCA0 :=
    Or.inr ⟨0,1,edge,edge.neg,sd d,sd (.neg d),by decide,by decide,rfl⟩
  have e : D (.all 0 (.iff edge edge.neg.neg)) := by
    apply prove
    intro W r
    simp [sAll,sIff,sNeg]
  exact mp (RMLogic.specializeClosure ⟨.premise _ m⟩) e

private theorem setLift {a b c : Formula} (ha : 1 ∉ a.fs)
    (hc : D (.exSet 1 c)) (h : D (.imp a (.imp c b))) :
    D (.imp a (.exSet 1 b)) := by
  let p := Formula.conj a (.allSet 1 b.neg)
  have inst : D (.imp (.allSet 1 b.neg) (b.neg.instSet 1 1)) :=
    ⟨.instSet 1 b.neg 1 _ rfl⟩
  have step : D (.imp p c.neg) := by
    apply complete
    intro W
    rw [W.imp,W.neg]
    intro hp g
    obtain ⟨f,u⟩ := (W.conj ..).mp hp
    have n := W.elim inst u
    unfold Formula.instSet at n
    rw [show update id 1 1 = (id : Nat → Nat) by
      funext i; by_cases e : i = 1 <;> simp [e]] at n
    exact (W.neg _).mp ((W.satId _).mp n) (W.elim₂ h f g)
  have hp : 1 ∉ p.fs := by
    simp [p,Formula.conj,Formula.fs,ha]
  have allC : D (.imp p (.allSet 1 c.neg)) :=
    ⟨.mp (.distSet 1 p c.neg hp) (.genSet 1 step.some)⟩
  apply complete
  intro W
  rw [W.imp,Formula.exSet,W.neg]
  intro f u
  exact (W.neg _).mp (W.sound hc) (W.elim allC ((W.conj ..).mpr ⟨f,u⟩))

private theorem unboundedSat (r : Env w) (p : Formula) (h : 3 ∉ p.fv) :
    S w r (unbounded p) ↔ ∀ b, ∃ x, b < x ∧ S w (update r 0 x) p := by
  change S w r (.all 3 (.ex 0 (.conj (lt (v 3) (v 0)) p))) ↔ _
  simp [sAll,sEx,sAnd,sLt,update_comm (show (3:Nat) ≠ 0 by decide),sIdle w _ h]

private theorem realizeClass :
    D (.imp (unbounded edge) (.exSet 1 (.conj (unbounded member) classSet))) := by
  apply setLift (by decide) classExists
  apply prove
  intro W r
  simp only [sImp,sAnd,classSet,sAll,sIff,unboundedSat W _ edge (by decide),
    unboundedSat W _ member (by decide)]
  intro large e
  refine ⟨?_,e⟩
  intro b
  obtain ⟨x,hx,h⟩ := large b
  exact ⟨x,hx,(e x).mpr h⟩

theorem singleton : Expected.singleton := by
  intro k _
  suffices d : D (.imp (coloring k) (solution k)) from ⟨.genSet 0 d.some⟩
  apply prove
  intro W r
  rw [sImp]
  intro color
  let R := fun x i => S W (update (update r 1 i) 0 x) edge
  have cover : ∀ x, ∃ i : W.Num, i < k ∧ R x i := by
    intro x
    obtain ⟨i,h⟩ := (sEx ..).mp ((sAll ..).mp color x)
    obtain ⟨l,g⟩ := (sAnd ..).mp h
    refine ⟨i,?_,?_⟩
    · change S W _ (lt (v 1) (numeral k)) at l
      simpa [sLt,numeralEval] using l
    · have e := ((sAnd ..).mp g).1
      rw [update_comm (show (0:Nat) ≠ 1 by decide)] at e
      exact e
  obtain ⟨i,l,h⟩ := largeClass W R k cover
  apply (sEx ..).mpr
  refine ⟨i,(sAnd ..).mpr ⟨?_,?_⟩⟩
  · change S W _ (lt (v 1) (numeral k))
    simpa [sLt,numeralEval] using l
  · exact (sImp ..).mp (sound W _ realizeClass) ((unboundedSat W _ edge (by decide)).mpr h)

end
end PC2D1.FND05.RMSingletonRamsey
