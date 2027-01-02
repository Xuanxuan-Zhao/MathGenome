import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BorelSeparator
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BorelTruth

namespace PC2D1.FND05.C05_04
open SequenceTrees Lightface BorelSyntax C05_01 Oracle

private theorem represent {z : Base} {A : Set Baire}
    (h : Sigma11 (m := 0) (r := 1) z (fun _ x => x 0 ∈ A)) :
    ∃ (T : Trees 0 1) (e : ℕ),
      computes e (oracle z) (characteristic (nodeSet T)) ∧ BorelSeparator.proj T = A := by
  obtain ⟨T, ⟨e, he⟩, eq⟩ := (trees z _).mp h
  refine ⟨T, e, he, ?_⟩
  ext x
  exact (Iff.of_eq (congrFun (congrFun eq Fin.elim0) (fun _ => x))).symm

theorem separation : Expected.separation := by
  refine ⟨BorelSeparator.separate, ?_⟩
  intro z A B ha hb dis
  obtain ⟨T, e, he, rfl⟩ := represent ha
  obtain ⟨S, d, hd, rfl⟩ := represent hb
  obtain ⟨_, _, _, _, compile⟩ := BorelSeparator.separate
  obtain ⟨D, _, _, valid⟩ := compile z T S e d he hd
  obtain ⟨h, left, right⟩ := valid dis
  exact ⟨⟨D,h⟩, left, right⟩

theorem suslinKleene : Expected.suslinKleene := by
  intro z A
  constructor
  · rintro ⟨C, rfl⟩
    exact BorelTruth.delta C
  · rintro ⟨ha, hb⟩
    obtain ⟨C, sub, dis⟩ := separation.2 z A Aᶜ ha hb disjoint_compl_right
    refine ⟨C, Set.Subset.antisymm ?_ sub⟩
    intro x hx
    by_contra h
    exact Set.disjoint_left.mp dis hx h

end PC2D1.FND05.C05_04
