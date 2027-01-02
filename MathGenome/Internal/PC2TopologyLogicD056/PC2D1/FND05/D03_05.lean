import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMOracle
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMProjection
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMAcaBridge

namespace PC2D1.FND05.D03
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function RMProjection RMOracle
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem rangesFromArithmetic : provesScheme ACA0 ranges := by
  intro s hs
  have e : s = close (.imp (injection 0) (imageExists 0)) := hs
  rw [e]
  apply viaFull (T := ACA0) Set.subset_union_left
  intro W r
  rw [sImp]
  intro _
  let a := Formula.ex 0 (graphAt 0 (v 0) (v 1))
  exact (sCollect W r 1 1 a (by simp [a,Formula.ex,graphAt,pairMem,Formula.fs])).mpr
    (ofScheme W (C := Formula.IsArithmetic) Set.subset_union_right a (by trivial) 1 r)

theorem jumpsFromArithmetic : provesScheme ACA0 jumps := by
  rintro _ ⟨u,b,hb,rfl⟩
  apply viaFull (T := ACA0) (a := collectSet 0 b (diagonal u)) Set.subset_union_left
  intro W r
  apply (sCollect W r 0 b _ hb).mpr
  obtain ⟨p,hp,d⟩ := numbering.2.2.2.2 u
  apply moveHas W.toWorld (ofScheme W (C := Formula.IsArithmetic) Set.subset_union_right
    p (RMAcaBridge.sigmaArithmetic hp) 0 r)
  intro n
  have h : S W.toWorld (update r 0 n) _ := W.satProof _ d
  exact ((sIff ..).mp h).symm

variable (W : Full (RCA0 ∪ jumps))
local notation "V" => W.toWorld

theorem jumpSet (u : Nat) (r : Env V) :
    Has V (fun n => S V (update r 0 n) (diagonal u)) := by
  obtain ⟨b,hb⟩ := RMProjection.outside (diagonal u).fs
  apply (sCollect W r 0 b _ hb).mp
  apply W.valid
  apply RMLogic.parameters
  apply RMLogic.specializeClosure
  exact ⟨.premise (comprehension 0 b (diagonal u)) (Or.inr ⟨u,b,hb,rfl⟩)⟩

/-- Pull membership back along the internally total single-valued index graph. -/
theorem indexPreimage (p : Oracle.Program) (j : Nat) (r : Env V) :
    Has V (fun n => belongs V j (P V (textCode p) (P V n 0))) := by
  let a := Formula.ex 0 (.conj (indexGraph p 1) (.mem (v 0) j))
  let b := Formula.ex 0 (.conj (indexGraph p 1) (Formula.mem (v 0) j).neg)
  obtain ⟨u,hu⟩ := RMProjection.outside (a.fs ∪ b.fs)
  simp only [Finset.mem_union,not_or] at hu
  have d := (coding p 1).1
  have ax : deltaInstance 61 u a b ∈ RCA0 :=
    Or.inr ⟨61,u,a,b,sx _ (sd (dc d (.mem ..))),sx _ (sd (dc d (.neg (.mem ..)))),
      hu.1,hu.2,rfl⟩
  have imp : Derives RCA0 (.imp (.all 61 (.iff a b.neg)) (collectSet 61 u a)) :=
    RMLogic.specializeClosure ⟨.premise _ ax⟩
  have h : S V r _ := W.satProof _ imp
  have ok : S V r (.all 61 (.iff a b.neg)) := by
    simp [a,b,sAll,sIff,sNeg,sEx,sAnd,indexS,indexN,tagsN,args,sMem]
  apply moveHas V ((sCollect W r 61 u a hu.1).mp ((sImp ..).mp h ok))
  intro n
  simp [a,sEx,sAnd,indexS,indexN,tagsN,args,sMem]

/-- Project the graph by running the bounded test with slot zero as
witness. The auxiliary oracle repeats the graph in every column. -/
theorem imageFromJump (g : Nat) (r : Env V) :
    Has V (fun n => ∃ y, edge V g y n) := by
  let a := graphAt g (v 0) (v 1)
  have bound : ∀ i ∈ a.fv, i ≤ 1 := by
    intro i hi
    change i ∈ (graphAt 0 (v 0) (v 1)).fv at hi
    have h : (graphAt 0 (v 0) (v 1)).fv = {0,1} := by decide
    simp [h] at hi
    omega
  obtain ⟨u,hu⟩ := paired V (boundedCA W) (.mem (v 1) g) (.mem ..) 0 1 (by decide) r
  have cols : RMOracleBounded.Compiler.Columns V u a := by
    intro j hj x
    have : j = g := by simpa [a,graphAt,pairMem,Formula.fs] using hj
    subst j
    simpa only [sMem,ev,update_self,belongs,RMOracleBounded.question] using hu g x
  obtain ⟨c,hc⟩ := decoder a (.mem ..) 1 bound
  obtain ⟨j,hj⟩ := jumpSet W u r
  apply moveHas V (indexPreimage W (program c) j r)
  intro n
  simp only [hj,diagonalS,update_self]
  let ρ : Env V := fun _ => n
  have h := RMOracle.correct c u (tagsN V (args V ρ) 1)
    (fun y => S V (update (args V ρ) 0 y) a) (fun y => hc V u ρ _ y cols)
  simpa [a,graphAt,pairMem,sMem,ep,edge,tagsN,args,ρ] using h

theorem rangesFromJumps : provesScheme (RCA0 ∪ jumps) ranges := by
  intro s hs
  have e : s = close (.imp (injection 0) (imageExists 0)) := hs
  rw [e]
  apply viaFull Set.subset_union_left
  intro U r
  rw [sImp]
  intro _
  apply (sCollect U r 1 1 (.ex 0 (graphAt 0 (v 0) (v 1)))
    (by simp [Formula.ex,graphAt,pairMem,Formula.fs])).mpr
  apply moveHas U.toWorld (imageFromJump U 0 r)
  intro n
  simp [sEx,graphAt,pairMem,sMem,ep,edge]

theorem rangesAndJumps : Expected.rangesAndJumps := by
  have ar : provesScheme (RCA0 ∪ ranges) arithmeticComprehension :=
    RMLogic.transfer Set.subset_union_left fromRanges projection
  exact ⟨⟨rangesFromArithmetic,ar⟩,
    ⟨jumpsFromArithmetic,RMLogic.transfer Set.subset_union_left rangesFromJumps ar⟩,
    ⟨RMLogic.transfer Set.subset_union_left ar jumpsFromArithmetic,rangesFromJumps⟩,
    RMAcaBridge.derivability⟩

end
end PC2D1.FND05.D03
