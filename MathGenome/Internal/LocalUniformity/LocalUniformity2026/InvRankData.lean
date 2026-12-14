import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankData

namespace LocalUniformity.InvRankData

noncomputable section

namespace Filtration

open InvRankDataSpec.Filtration.Types

def lieLayerSpace.{a, b} : lieLayerSpaceType.{a, b} :=
  @InvRankDataSpec.Filtration.lieLayerSpace.{a, b}

def lastBracketSpace.{a, b} : lastBracketSpaceType.{a, b} :=
  @InvRankDataSpec.Filtration.lastBracketSpace.{a, b}

def RankAtMost.{a, b} : RankAtMostType.{a, b} :=
  @InvRankDataSpec.Filtration.RankAtMost.{a, b}

def weightBracketSpace.{a, b} : weightBracketSpaceType.{a, b} :=
  @InvRankDataSpec.Filtration.weightBracketSpace.{a, b}

def coefficientKernel.{a, b} : coefficientKernelType.{a, b} :=
  @InvRankDataSpec.Filtration.coefficientKernel.{a, b}

abbrev CoefficientSpace.{a, b} : CoefficientSpaceType.{a, b} :=
  @InvRankDataSpec.Filtration.CoefficientSpace.{a, b}

def coefficientProjection.{a, b} : coefficientProjectionType.{a, b} :=
  @InvRankDataSpec.Filtration.coefficientProjection.{a, b}

def projectedCoefficient.{a, b} : projectedCoefficientType.{a, b} :=
  @InvRankDataSpec.Filtration.projectedCoefficient.{a, b}

end Filtration

open InvRankDataSpec.Types

def lieLayerSpace.{a, b} : lieLayerSpaceType.{a, b} :=
  @InvRankDataSpec.lieLayerSpace.{a, b}

/-- Taking the span preserves the original Lie layer of a model with an adapted basis. -/
theorem coe_lieLayerSpace {G : NilpotentLieGroup} {t d : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) (i : ℕ) :
    (lieLayerSpace M i : Set G.Algebra) = M.lieLayer i := by
  obtain ⟨j, _, hj⟩ := B.adapted_tail i
  change (Submodule.span ℝ (M.lieLayer i) : Set G.Algebra) = M.lieLayer i
  rw [hj, Submodule.span_eq]

def lastBracketSpace.{a, b} : lastBracketSpaceType.{a, b} :=
  @InvRankDataSpec.lastBracketSpace.{a, b}

def RankAtMost.{a, b} : RankAtMostType.{a, b} :=
  @InvRankDataSpec.RankAtMost.{a, b}

def weightBracketSpace.{a, b} : weightBracketSpaceType.{a, b} :=
  @InvRankDataSpec.weightBracketSpace.{a, b}

def coefficientKernel.{a, b} : coefficientKernelType.{a, b} :=
  @InvRankDataSpec.coefficientKernel.{a, b}

abbrev CoefficientSpace.{a, b} : CoefficientSpaceType.{a, b} :=
  @InvRankDataSpec.CoefficientSpace.{a, b}

def coefficientProjection.{a, b} : coefficientProjectionType.{a, b} :=
  @InvRankDataSpec.coefficientProjection.{a, b}

def projectedCoefficient.{a, b} : projectedCoefficientType.{a, b} :=
  @InvRankDataSpec.projectedCoefficient.{a, b}

abbrev Nilsequence.{a, b} : NilsequenceType.{a, b} :=
  @InvRankDataSpec.Nilsequence.{a, b}

def Nilsequence.eval.{a, b} : Nilsequence_evalType.{a, b} :=
  @InvRankDataSpec.Nilsequence.eval.{a, b}

def Nilsequence.IsControlled.{a, b} : Nilsequence_IsControlledType.{a, b} :=
  @InvRankDataSpec.Nilsequence.IsControlled.{a, b}

def IsControlledNilsequence.{a, b} : IsControlledNilsequenceType :=
  @InvRankDataSpec.IsControlledNilsequence.{a, b}

def shiftDegree : shiftDegreeType :=
  @InvRankDataSpec.shiftDegree

abbrev ShiftTest.{a, b} : ShiftTestType.{a, b} :=
  @InvRankDataSpec.ShiftTest.{a, b}

def ShiftTest.eval.{a, b} : ShiftTest_evalType.{a, b} :=
  @InvRankDataSpec.ShiftTest.eval.{a, b}

def ShiftTest.IsControlled.{a, b} : ShiftTest_IsControlledType.{a, b} :=
  @InvRankDataSpec.ShiftTest.IsControlled.{a, b}

def OneBoundedOnSegment : OneBoundedOnSegmentType :=
  @InvRankDataSpec.OneBoundedOnSegment

def truncateToSegment : truncateToSegmentType :=
  @InvRankDataSpec.truncateToSegment

def derivative : derivativeType :=
  @InvRankDataSpec.derivative

def HasFourShiftProperty.{a, b} : HasFourShiftPropertyType.{a, b} :=
  @InvRankDataSpec.HasFourShiftProperty.{a, b}

def RankCorrelation.{a, b} : RankCorrelationType :=
  @InvRankDataSpec.RankCorrelation.{a, b}

def PostReductionCorrelation.{a, b} : PostReductionCorrelationType :=
  @InvRankDataSpec.PostReductionCorrelation.{a, b}

def InverseAtOrder.{a, b} : InverseAtOrderType :=
  @InvRankDataSpec.InverseAtOrder.{a, b}

end

end LocalUniformity.InvRankData
