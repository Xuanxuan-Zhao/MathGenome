import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ScottExtraction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ScottSearch

namespace PC2D1.FND05.C04_09
open ScottSearch
universe u v

theorem equivalences : Expected.equivalences.{u,v} := by
  intro L S A _
  constructor
  · constructor
    · intro h
      obtain ⟨k, p, hp⟩ := ScottExtraction.relative S A h
      exact ⟨k, p, expandedSearch S A p hp⟩
    · rintro ⟨k, p, hp⟩
      exact expandedForget S A p hp
  · refine ⟨ScottExtraction.relative S A, ?_⟩
    rintro ⟨k, p, hp⟩
    exact expandedForget S A p (expandedSearch S A p hp)

theorem uniform : Expected.uniform.{u,v} := by
  intro L S A _
  exact ⟨ScottExtraction.uniform S A, fun h =>
    expandedEmpty S A Fin.elim0 (expandedSearch S A Fin.elim0 h)⟩

end PC2D1.FND05.C04_09
