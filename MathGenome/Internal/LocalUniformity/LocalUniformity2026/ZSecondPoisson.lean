import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSecondPoissonExpand
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSecondPoissonRegroup

namespace LocalUniformity.Eisenstein.SecondPoisson

open SecondPoissonSpec

theorem diagonalBound : diagonalBoundStatement := SecondPoissonExpand.diagonalBound

theorem reindex : reindexStatement := SecondPoissonExpand.reindex

theorem fiberBound : fiberBoundStatement := SecondPoissonExpand.fiberBound

theorem multiplier : multiplierStatement := SecondPoissonExpand.multiplier

theorem decomposition : decompositionStatement := by
  intro I moduli S M hm hExclusions hModulus Φ f CΦ cI hMajorant hcI
    H L F totalScale hH hL hF hHScale hLFScale ξ₁
  obtain ⟨cξ, hcξ, hExpansion⟩ := SecondPoissonExpand.expansion
    I moduli S M hm hExclusions hModulus Φ f CΦ cI hMajorant hcI
    H L F totalScale hH hL hF hHScale hLFScale ξ₁
  obtain ⟨hWeight, hRegroup⟩ := SecondPoissonRegroup.regroup
    I moduli S M hm hExclusions hModulus Φ f CΦ cI hMajorant hcI
    H L F totalScale hH hL hF hHScale hLFScale cξ hcξ
  refine ⟨fun a ξ => SecondPoissonRegroupSpec.rowWeight cξ a.val.1 ξ, hWeight, ?_⟩
  intro U hSmooth hSupport
  exact (hExpansion U).trans (congrArg
    (fun z : ℂ => diagonal S f U I.upper cI totalScale H L F + z.re)
    (hRegroup U hSmooth hSupport))

end LocalUniformity.Eisenstein.SecondPoisson
