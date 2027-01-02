import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmittedLine
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OmegaComputable
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLineEnumeration
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogic

namespace PC2D1.FND05.OmittedLine
open FND04 TwoSort RM RMVector RMSubspace RMLineEnumeration OmegaComputable OmegaIdeal
open RMOracleBounded Function RMLogic.Semantics
local instance : (Arithmetic.lang []).Structure Nat := Arithmetic.standard
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open RMGraphs in
private theorem input : Derives RCA0 (.imp givenSpace hypothesis) := by
  apply prove
  intro w r
  rw [sImp]
  intro h
  have f := facts w r h
  have a := (sAnd ..).mp ((sAnd ..).mp h).2
  rw [hypothesis,sAnd,sAnd,sameCode,sNeg,sEq,ev,ev]
  exact ⟨a.1,(sAnd ..).mp a.2 |>.1,f.ne⟩

section
variable [Nonempty REC]
private theorem bad : ∃ (r : ℕ → ℕ) (s : ℕ → REC),
    rationalField.Realize REC r s ∧ givenSpace.Realize REC r s ∧
    ¬ (Formula.exSet 6 nonzeroProper).Realize REC r s := by
  have n : ¬ Valid REC (D03_09.principle true false).val := by
    intro h
    have m : Models REC (RCA0 ∪ {D03_09.principle true false}) := by
      rintro t (ht|ht)
      · exact gap.1 t ht
      · obtain rfl : t = D03_09.principle true false := ht
        exact h
    have k := RMLogic.sound REC m D03_09.subspaces.2.2.1
    apply gap.2
    rintro t (ht|ht)
    · exact gap.1 t ht
    · obtain rfl : t = RMTrees.weakKonig := ht
      exact k
  change ¬ Valid REC (close (.imp (.conj rationalField givenSpace)
    (.exSet 6 nonzeroProper))).val at n
  rw [validClose] at n
  simp only [Valid,Formula.Realize,Std.conj,not_forall] at n
  obtain ⟨r,s,⟨q,h⟩,e⟩ := n
  exact ⟨r,s,q,h,e⟩

private theorem omitted {r : ℕ → ℕ} {s : ℕ → REC}
    (h : givenSpace.Realize REC r s)
    (n : ¬ (Formula.exSet 6 nonzeroProper).Realize REC r s) :
    ¬ (Formula.exSet 6 multiples).Realize REC r s := by
  simp only [Formula.exSet,Formula.Realize,not_forall,not_not] at n ⊢
  rintro ⟨Y,y⟩
  have a := RMLogic.sound REC gap.1 lineCore r (update s 6 Y)
  rw [Formula.Realize,Formula.Realize,updateSet REC givenSpace (by decide)] at a
  have b := a h y
  rw [RMSubspace.result,Std.conj,separates,Std.conj] at b
  exact n ⟨Y,b.1.1⟩

private theorem ri (r : ℕ → ℕ) (s : ℕ → REC) (a b : Formula) :
    (a.iff b).Realize REC r s ↔ (a.Realize REC r s ↔ b.Realize REC r s) := by
  rw [Formula.iff,Std.conj,Formula.Realize,Formula.Realize]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

private theorem externalGraph (r : ℕ → ℕ) (s : ℕ → REC) (G : REC)
    (h : correct.Realize REC r (update s 7 G)) :
    (∀ i, ∃! x, pairN i x ∈ G.val) ∧
    (∀ x, (∃ i, pairN i x ∈ G.val) ↔
        ∃ a, a ∈ (s 0).val ∧ pairN (pairN a (r 3)) x ∈ (s 5).val) := by
  rw [correct,Std.conj,Std.conj,Std.conj] at h
  obtain ⟨t,o,_,l⟩ := h
  constructor
  · simp [functionOn,Formula.Realize,Std.ex,Std.conj,graphAt,pairMem,rPair,
      FirstOrder.Language.Term.realize_var] at t
    exact t
  · simp [rangeLaw,projected,multiple,witness,atPair,ri,Std.ex,Std.conj,
      holds,op,graphAt,pairMem,Formula.Realize,rPair] at l
    simp [atPair,output,ri,Std.conj,Std.disj,holds,op,sameCode,graphAt,pairMem,
      Formula.Realize,rPair] at o
    intro x
    constructor
    · exact fun e => ((l x).mp e).2
    · rintro ⟨a,k,p⟩
      exact ⟨a,(o a x).mpr (.inl ⟨k,p⟩)⟩

end

theorem countermodel : Expected := by
  refine ⟨ideal,?_,?_⟩
  · intro inst
    obtain ⟨r,s,q,h,n⟩ := bad
    have a := RMLogic.sound REC gap.1 input r s
    rw [Formula.Realize] at a
    have b := a h
    have nz := b
    rw [hypothesis,Std.conj,Std.conj,sameCode,Formula.Realize,Std.eq] at nz
    have e := RMLogic.sound REC gap.1 enumeration.2.1 r s
    simp only [Formula.exSet,Formula.Realize,not_forall,not_not] at e
    obtain ⟨G,g⟩ := e
    have c := RMLogic.sound REC gap.1 enumeration.2.2 r (update s 7 G)
    rw [Formula.Realize,Formula.Realize,updateSet REC hypothesis (by decide)] at c
    have u := c b g
    obtain ⟨t,l⟩ := externalGraph r s G u
    refine ⟨gap.1,gap.2,r,s,G,q,h,nz.2.2,n,g,u,t,l,?_⟩
    rintro ⟨Y,m,y⟩
    apply omitted h n
    simp only [Formula.exSet,Formula.Realize,not_forall,not_not]
    refine ⟨⟨Y,m⟩,?_⟩
    simp [multiples,ri,witness,holds,op,graphAt,pairMem,Std.ex,Std.conj,
      Formula.Realize,rPair]
    exact fun x => (y x).trans (l x)
  · let _ : Nonempty REC := ideal.1.to_subtype
    obtain ⟨r,s,q,h,n⟩ := bad
    intro d
    have a := RMLogic.sound REC gap.1 (RMLogic.specializeClosure
      (a := .imp (.conj rationalField givenSpace) (.exSet 6 multiples)) d) r s
    rw [Formula.Realize,Std.conj] at a
    exact omitted h n (a ⟨q,h⟩)
end PC2D1.FND05.OmittedLine
