import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D02_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProgressLift
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorType

namespace PC2D1.FND04.D02_02
open Arithmetic HilbertSyntax PABase InductionOrders FiniteRecords CantorCompare Graph
open ProgressLift Function Ordinal
open CantorAdd hiding plus
attribute [local instance] PAUnits.modelRing ProgressLift.expanded
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {a c s : F} (g : Graphs a c s)
include g

/-- Restriction uses a formula guarded by comparison with the small
bound. In particular, the predicate to which we apply TI is definable
even in a nonstandard model with arbitrary values of its parameters. -/
theorem restrictInstances {i j : Nat} (hi : Cantor.Term i) (hj : Cantor.Term j)
    (lt : Cantor.Lt i j) (h : Instances (pres a c) j) :
    Instances (pres a c) i := by
  intro x Y
  let f := ((pres a c).before (.var x) (numeral i)).imp Y
  apply (tiW g i x Y).mpr
  intro W ρ hp
  have guardAt (t : W.N) : predAt ρ x f t ↔ (LTc t (i : W.N) → predAt ρ x Y t) := by
    simp only [predAt, f, impX, beforeW _ g.hc, FirstOrder.Language.Term.realize_var,
      update_self, numW]
  have large := (tiW g j x f).mp (h x f) W ρ
  have inside (t : W.N) (ht : OK t) (k : LTc t (i : W.N)) : LTc t (j : W.N) :=
    transC t ht _ _ (okCast i hi) (okCast j hj) k (ltCast i j hi hj lt)
  have prog : Progressive (Seg (j : W.N)) (predAt ρ x f) := by
    intro t ht ih
    apply (guardAt t).mpr
    intro k
    apply hp t ⟨ht.1,k⟩
    intro u hu hut
    exact (guardAt u).mp (ih u ⟨hu.1,inside u hu.1 hu.2⟩ hut) hu.2
  intro t ht k
  exact (guardAt t).mp (large prog t ht (inside t ht k)) k

/-- The empty segment starts the iteration one step before the tower at 1. -/
theorem emptyInstances : Instances (pres a c) 0 := by
  intro x Y
  apply (tiW g 0 x Y).mpr
  intro W ρ _ t _ lt
  rw [Nat.cast_zero] at lt
  exact ((CantorCompare.first t).2 lt).elim

theorem allInstances (i : Nat) (hi : Cantor.Term i) : Instances (pres a c) i := by
  obtain ⟨v,fold,bij,cmpOrd⟩ := Cantor.orderType
  have step (ξ : Ordinal.{0})
      (h : ∃ j, Cantor.Term j ∧ v j = ξ ∧ Instances (pres a c) j) :
      ∃ j, Cantor.Term j ∧ v j = ω ^ ξ ∧ Instances (pres a c) j := by
    obtain ⟨j,hj,rfl,inst⟩ := h
    refine ⟨Pack.pack j 0, (Cantor.cell _ _).mpr ⟨hj,Cantor.zero.1,.inl rfl⟩,
      ?_, segmentStep g j hj inst⟩
    have hs : Cantor.Sorted [j] := by simp [Cantor.Sorted,hj]
    simpa only [Pack.payload,List.foldr_cons,List.foldr_nil,add_zero] using fold [j] hs
  have vz : v 0 = 0 := fold [] (by simp [Cantor.Sorted])
  obtain ⟨n,hn⟩ := (Cantor.towers (v i)).mp (bij.1 hi)
  have tower (k : Nat) : ∃ j, Cantor.Term j ∧
      v j = (fun z : Ordinal.{0} => ω ^ z)^[k] 1 ∧ Instances (pres a c) j := by
    induction k with
    | zero =>
      simpa only [iterate_zero_apply,opow_zero] using
        step 0 ⟨0,Cantor.zero.1,vz,emptyInstances g⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      exact step _ ih
  obtain ⟨j,hj,eqj,inst⟩ := tower n
  rw [← eqj] at hn
  exact restrictInstances g hi hj ((cmpOrd i j hi hj).mpr hn) inst

omit g in
theorem fixedSegments : expected := by
  obtain ⟨a,ua,ha⟩ := unaryGraph (fun _ => check) _ checkStd gcheck.rep
  obtain ⟨c,uc,hc⟩ := binaryGraph (@cmp) _ cmpStd gcmp.rep
  obtain ⟨s,us,hs⟩ := binaryGraph (@CantorAdd.plus) _ (fun _ _ => rfl) gplus.rep
  obtain ⟨m,_,hm⟩ := binaryGraph (@copies) _ (fun _ _ => rfl) gcopies.rep
  obtain ⟨n,_,hn⟩ := unaryGraph (fun _ => size) _ sizeStd gsize.rep
  have graphs : Graphs a c s := ⟨ha,hc,hs⟩
  refine ⟨pres a c,a,c,s,n,m,_,rfl,rfl,rfl,rfl,rfl,ua,uc,gplus.pr,us,
    CantorAdd.laws hc ha hs hn hm,?_,?_,allInstances graphs⟩
  · intro i
    let inst := standardExpansion [1] (fun _ _ => False)
    let ρ := update (fun _ : Nat => 0) 1 i
    exact (extendSat ρ (yes a (v 1))).trans
      ((ha std ρ (v 1) (succ zero)).trans (okStd i))
  · intro i j
    let inst := standardExpansion [1] (fun _ _ => False)
    let ρ := update (update (fun _ : Nat => 0) 1 i) 2 j
    exact (extendSat ρ (before c (v 1) (v 2))).trans
      ((hc std ρ (v 1) (v 2) (succ zero)).trans (ltStd i j))

end PC2D1.FND04.D02_02
