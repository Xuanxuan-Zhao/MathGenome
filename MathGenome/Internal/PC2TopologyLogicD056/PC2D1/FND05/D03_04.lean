import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMDyadicCover
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMCantorCover

namespace PC2D1.FND05.D03_04
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMArithmetic RMReals Function
open D03 RMTrees RMDyadicCover RMDyadicCover.Sets RMCantorCover
local notation "D" => Derives RCA0
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem subMember (τ : Nat → Nat) (l u x : Nat) :
    (RMCantorCover.inside l u x).subst v τ = RMCantorCover.inside (τ l) (τ u) (τ x) := by
  simp only [RMCantorCover.inside,endpoints,above,RMCantorCover.below,unpack,boundedEx,comparison,tri,
    graphAt,pairMem,ltF,lt,subSample,subAr,Formula.ex,Formula.conj,
    subAll,subMem,subEq,subNeg,subImp]

private theorem bridge (w : World) (x : Nat) (i : w.Num) :
    Inside w 2 3 x i ↔ InInterval w 2 3 x i := by
  constructor
  · rintro ⟨j,k,h,g,a,b⟩
    exact ⟨⟨j,h,a⟩,k,g,b⟩
  · rintro ⟨⟨j,h,a⟩,k,g,b⟩
    exact ⟨j,k,h,g,a,b⟩

private theorem excludes : D (.imp goodListing weakKonig.val.neg) := by
  apply entail
  intro w rich h
  apply (w.neg _).mpr
  intro wk
  let r := w.val ∘ v
  have g := (sId w goodListing).mpr h
  rw [goodListing,sAnd,sIntervals,sAnd,sNeg] at g
  obtain ⟨⟨hl,hu,_⟩,cov,miss⟩ := g
  rw [RMCantorCover.covers,allSets w rich] at cov
  have cover (x : Nat) (p : UnitPoint w x) : ∃ i, InInterval w 2 3 x i := by
    have c := cov x
    unfold Formula.instSet at c
    change S w r ((Formula.imp (unitName 4) (.ex 0 (RMCantorCover.inside 2 3 4))).subst v
      (update id 4 x)) at c
    simp only [subImp,subUnit,Formula.ex,subNeg,subAll,subMember] at c
    change S w r (.imp (unitName x) (.ex 0 (RMCantorCover.inside 2 3 x))) at c
    simpa only [sImp,sUnit,sEx,RMCantorCover.sInside,update_self,bridge,p,true_implies] using c
  obtain ⟨k,hk⟩ := compact w rich wk hl hu cover
  apply miss
  rw [finiteCover,sEx]
  refine ⟨k,?_⟩
  rw [allSets w rich]
  intro x
  unfold Formula.instSet
  change S w (update r 8 k) ((Formula.imp (unitName 4)
    (boundedEx true 0 (v 8) (RMCantorCover.inside 2 3 4))).subst v (update id 4 x))
  simp only [boundedEx,comparison,Formula.conj,Formula.ex,subNeg,subImp,subAll,subUnit,
    subMember,subAr]
  change S w (update r 8 k) (.imp (unitName x)
    (boundedEx true 0 (v 8) (RMCantorCover.inside 2 3 x)))
  simp only [sImp,sUnit,sHeadBody,update_self,bridge]
  exact hk x

private theorem toCompact : D (.imp weakKonig.val compactness) := by
  have free (i : Nat) : i ∉ weakKonig.val.neg.fs := by
    change i ∉ weakKonig.val.fs
    simp [weakKonig.property.2]
  have d : D (.imp counter weakKonig.val.neg) :=
    existsSetElim (free 2) (existsSetElim (free 3) excludes)
  apply prove
  intro w r
  have h := RMGraphs.sound w r d
  change S w r (.imp weakKonig.val counter.neg)
  simp only [sImp,sNeg] at h ⊢
  exact fun wk c => h c wk

private def rule := Formula.imp hyp (.exSet 1 (path 0 1))

private theorem toTree : D (.imp compactness weakKonig.val) := by
  have h : D (.imp compactness rule) := by
    apply prove
    intro w r
    have d := RMGraphs.sound w r (show D (.imp (.conj hyp noPath) counter) from reversal)
    change S w r (.imp counter.neg rule)
    simp only [rule,noPath,sImp,sAnd,sNeg] at d ⊢
    exact fun c t => Classical.byContradiction fun n => c (d ⟨t,n⟩)
  have f : rule.fv = ∅ := by decide
  have g : rule.fs = {0} := by decide
  change D (.imp compactness (close rule).val)
  simp only [close,f,g,Finset.sort_empty,Finset.sort_singleton,List.foldr_nil,List.foldr_cons]
  exact ⟨.mp (.distSet 0 _ _ (by decide)) (.genSet 0 h.some)⟩

theorem equivalence : Expected.equivalence := bothD toCompact toTree

end PC2D1.FND05.D03_04
