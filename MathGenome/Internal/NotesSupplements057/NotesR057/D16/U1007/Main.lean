import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1007.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1007.Transfer
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.IntegralOperators.Mercer

open MeasureTheory
open ExpandedFA.IntegralOperators
universe u

namespace NotesR057.D16.U1007

/-- R057-D16-1007. Both sides of the trace formula are preserved on the support,
which is compact and carries a full-support measure even when it is empty. -/
theorem realDiagonalTrace : Spec.RealDiagonalTrace.{u} := by
  intro Q _ _ _ _ μ _ k hK
  letI : CompactSpace μ.support := isCompact_iff_compactSpace.mp μ.isClosed_support.isCompact
  let ν : Measure μ.support := μ.comap Subtype.val
  obtain ⟨hpos, U, _, transfer⟩ := realSupportTransfer Q μ
  letI : ν.IsOpenPosMeasure := hpos
  obtain ⟨_, hdiag, htrace⟩ := transfer k
  obtain ⟨hKS, heq⟩ := htrace hK
  exact heq.trans ((Mercer.real_diagonal_trace μ.support ν _ hKS).trans hdiag.symm)

/-- R057-D16-1007. Unit 1005 uses the same L² kernel operator. -/
theorem complexDiagonalTrace : Spec.ComplexDiagonalTrace.{u} :=
  ContinuousTraceDiagonal.diagonal_trace

end NotesR057.D16.U1007
