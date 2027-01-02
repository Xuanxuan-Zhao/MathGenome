import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinSections

namespace PC2D1.FND06.D03_04
open FND05
universe u v

theorem kleeneTree : Expected.kleeneTree :=
  C05_06.kleeneTree none

theorem gandyBasis : Expected.gandyBasis := by
  intro A hn ha
  obtain ⟨x, hx, he⟩ := C05_07.gandyBasis A hn ha
  exact ⟨x, hx, he, rfl⟩

theorem countable : Expected.countable.{u} := by
  intro X t z D hd A ha hc x hx
  exact ThinSections.graphDelta (ThinSections.countable z D hd A ha hc x hx)

theorem sections : Expected.sections.{u,v} :=
  ThinSections.sections

end PC2D1.FND06.D03_04
