import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom

namespace LocalUniformity.Geom

noncomputable def nilpotentLieGroup.{a, b} : GeomSpec.nilpotentLieGroupType.{a, b} :=
  @LocalUniformity.NilpotentLieGroup.{a, b}

noncomputable def algebra.{a, b} : GeomSpec.algebraType.{a, b} :=
  @LocalUniformity.NilpotentLieGroup.Algebra.{a, b}

noncomputable def lowerCentral.{a, b} : GeomSpec.lowerCentralType.{a, b} :=
  @LocalUniformity.NilpotentLieGroup.lowerCentral.{a, b}

noncomputable def isExponential.{a, b} : GeomSpec.isExponentialType.{a, b} :=
  @LocalUniformity.NilpotentLieGroup.IsExponential.{a, b}

noncomputable def exp.{a, b} : GeomSpec.expType.{a, b} :=
  @LocalUniformity.NilpotentLieGroup.exp.{a, b}

noncomputable def log.{a, b} : GeomSpec.logType.{a, b} :=
  @LocalUniformity.NilpotentLieGroup.log.{a, b}

noncomputable def realPower.{a, b} : GeomSpec.realPowerType.{a, b} :=
  @LocalUniformity.NilpotentLieGroup.realPower.{a, b}

noncomputable def isLattice.{b} : GeomSpec.isLatticeType.{b} :=
  @LocalUniformity.IsLattice.{b}

noncomputable def isRationalSubgroup.{b} : GeomSpec.isRationalSubgroupType.{b} :=
  @LocalUniformity.IsRationalSubgroup.{b}

noncomputable def filteredLieGroup.{a, b} : GeomSpec.filteredLieGroupType.{a, b} :=
  @LocalUniformity.FilteredLieGroup.{a, b}

noncomputable def filteredNilmanifold.{a, b} : GeomSpec.filteredNilmanifoldType.{a, b} :=
  @LocalUniformity.FilteredNilmanifold.{a, b}

noncomputable def toFilteredLieGroup.{a, b} : GeomSpec.toFilteredLieGroupType.{a, b} :=
  @LocalUniformity.FilteredNilmanifold.toFilteredLieGroup.{a, b}

noncomputable def quotient.{a, b} : GeomSpec.quotientType.{a, b} :=
  @LocalUniformity.FilteredNilmanifold.Quotient.{a, b}

noncomputable def lieLayer.{a, b} : GeomSpec.lieLayerType.{a, b} :=
  @LocalUniformity.FilteredLieGroup.lieLayer.{a, b}

noncomputable def adaptedPolynomial.{a, b} : GeomSpec.adaptedPolynomialType.{a, b} :=
  @LocalUniformity.FilteredLieGroup.AdaptedPolynomial.{a, b}

noncomputable def eval.{a, b} : GeomSpec.evalType.{a, b} :=
  @LocalUniformity.FilteredLieGroup.AdaptedPolynomial.eval.{a, b}

noncomputable def isAdapted.{a, b} : GeomSpec.isAdaptedType.{a, b} :=
  @LocalUniformity.FilteredLieGroup.IsAdapted.{a, b}

noncomputable def dilate.{a, b} : GeomSpec.dilateType.{a, b} :=
  @LocalUniformity.FilteredNilmanifold.dilate.{a, b}

noncomputable def onGrid.{a, b} : GeomSpec.onGridType.{a, b} :=
  @LocalUniformity.FilteredLieGroup.OnGrid.{a, b}

noncomputable def orderedExponential.{a, b} : GeomSpec.orderedExponentialType.{a, b} :=
  @LocalUniformity.orderedExponential.{a, b}

noncomputable def basisTail.{a, b} : GeomSpec.basisTailType.{a, b} :=
  @LocalUniformity.basisTail.{a, b}

noncomputable def adaptedIntegralBasis.{a, b} : GeomSpec.adaptedIntegralBasisType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.{a, b}

noncomputable def orderedChart.{a, b} : GeomSpec.orderedChartType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.orderedChart.{a, b}

noncomputable def stepCost.{a, b} : GeomSpec.stepCostType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.stepCost.{a, b}

noncomputable def chainCost.{a, b} : GeomSpec.chainCostType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.chainCost.{a, b}

noncomputable def chainDistance.{a, b} : GeomSpec.chainDistanceType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.chainDistance.{a, b}

noncomputable def quotientDistance.{a, b} : GeomSpec.quotientDistanceType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.quotientDistance.{a, b}

noncomputable def lipschitzObservable.{a, b} : GeomSpec.lipschitzObservableType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.LipschitzObservable.{a, b}

noncomputable def lipschitzNorm.{a, b} : GeomSpec.lipschitzNormType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.lipschitzNorm.{a, b}

noncomputable def rationalHeight : GeomSpec.rationalHeightType :=
  @LocalUniformity.rationalHeight

noncomputable def rationalEntryHeightAtMost : GeomSpec.rationalEntryHeightAtMostType :=
  @LocalUniformity.RationalEntryHeightAtMost

noncomputable def structureConstantsHeightAtMost.{a, b} : GeomSpec.structureConstantsHeightAtMostType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.structureConstantsHeightAtMost.{a, b}

noncomputable def subgroupHeightAtMost.{a, b} : GeomSpec.subgroupHeightAtMostType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.subgroupHeightAtMost.{a, b}

noncomputable def smoothOn.{a, b} : GeomSpec.smoothOnType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.smoothOn.{a, b}

noncomputable def denominatorAtMost.{a, b} : GeomSpec.denominatorAtMostType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.denominatorAtMost.{a, b}

noncomputable def complexityAtMost.{a, b} : GeomSpec.complexityAtMostType.{a, b} :=
  @LocalUniformity.FilteredNilmanifold.complexityAtMost.{a, b}

noncomputable def isPrimitiveCentralPeriod.{a, b} : GeomSpec.isPrimitiveCentralPeriodType.{a, b} :=
  @LocalUniformity.IsPrimitiveCentralPeriod.{a, b}

noncomputable def hasCentralFrequency.{a, b} : GeomSpec.hasCentralFrequencyType.{a, b} :=
  @LocalUniformity.HasCentralFrequency.{a, b}

end LocalUniformity.Geom
