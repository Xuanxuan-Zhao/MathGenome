import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_15
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OmegaComputable
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OmegaLow
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_07

namespace PC2D1.FND05.D03
open FND04 TwoSort RM RMTrees OmegaIdeal RMBranching RMOracleBounded RMRecords
local instance : (Arithmetic.lang []).Structure Nat := Arithmetic.standard
variable {I : Set (Set ℕ)} [Nonempty I]

private theorem binaryTwo (ρ : ℕ → ℕ) (η : ℕ → I)
    (h : (binaryTree 0).Realize I ρ η) : (atMostTwo 0).Realize I ρ η := by
  obtain ⟨ht,hb⟩ := (rBinary _ _ _).mp h
  have freshIndex : RMRecords.fresh ((v 0).varFinset ∪ (v 1).varFinset ∪
      (v 2).varFinset ∪ (v 5).varFinset) = 6 := by decide
  simp only [atMostTwo,allNodes,childLabel,freshIndex]
  simp [Std.conj,Std.ex,Std.disj,
    Formula.Realize,rTree,rNode,rAgrees,Std.read,ht]
  intro l b d _
  refine ⟨0,1,?_⟩
  rintro x B D hn _ rfl
  exact (hb _ B D hn l (Nat.lt_succ_self _)).imp Eq.symm Eq.symm

theorem acaToWkl (h : Models I ACA0) : Models I WKL0 := by
  intro s hs
  rcases hs with e | e
  · exact h s (Or.inl e)
  have es : s = weakKonig := e
  rw [es, weakKonig, RMLogic.Semantics.validClose]
  have d := twoMeaningsOfBinaryBranching.2.1.1
    (close (.imp (.conj (infiniteTree 0) (atMostTwo 0)) (.exSet 1 (RMTrees.path 0 1)))) rfl
  have p := RMLogic.Semantics.sound I h d
  rw [RMLogic.Semantics.validClose] at p
  simp only [Valid,Formula.Realize,Std.conj] at p ⊢
  exact fun ρ η ⟨hi,hb⟩ => p ρ η ⟨hi,binaryTwo ρ η hb⟩

theorem standardNumberModels : Expected.standardNumberModels := by
  refine ⟨OmegaIdeal.base, fun I _ hi => ⟨konig I hi, arithmetic I hi⟩,
    fun _ _ h s hs => h s (Or.inl hs), ?_, fun _ _ => acaToWkl, ?_⟩
  · let : Nonempty OmegaComputable.REC := OmegaComputable.ideal.1.to_subtype
    exact ⟨_,inferInstanceAs (Nonempty OmegaComputable.REC),OmegaComputable.gap⟩
  · obtain ⟨I,hi,hp,_,hj⟩ := OmegaLow.lowIdeal
    let : Nonempty I := hi.1.to_subtype
    exact ⟨I,inferInstance,(konig I hi).mpr hp,fun ha => hj ((arithmetic I hi).mp ha)⟩

end PC2D1.FND05.D03
