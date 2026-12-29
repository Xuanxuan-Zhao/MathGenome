import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_BLOCK_O
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BlockHolomorphic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BlockDimension

namespace FourVolumes.AN05.BlockO

/-- The ambient presentation exists in every dimension. Its scalar sections
are identified by BlockHolomorphic.scalarSections. -/
theorem presentation : presentationType := by
  intro n
  obtain ⟨A, he⟩ := (BlockHolomorphic.vanishing n).1
  exact ⟨A, he, ManifoldForms.existsComplex A 0⟩

theorem rectangleO : rectangleOType := by
  intro n A he C Q q hq
  cases q with
  | zero => exact False.elim (Nat.lt_irrefl 0 hq)
  | succ k => exact ((BlockHolomorphic.vanishing n).2 A he C).1 Q k

theorem rectangleBound : rectangleBoundType := by
  intro n Q
  exact (BlockDimension.rectangle Q).2

theorem planarO : planarOType := by
  intro n A he C Q q hq
  cases q with
  | zero => exact False.elim (Nat.lt_irrefl 0 hq)
  | succ k => exact ((BlockHolomorphic.vanishing n).2 A he C).2 Q k

theorem planarBound : planarBoundType := by
  intro n Q
  exact (BlockDimension.planar Q).2

end FourVolumes.AN05.BlockO
