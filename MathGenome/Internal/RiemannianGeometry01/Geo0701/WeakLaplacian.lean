import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian

namespace Geo0701.WeakLaplacian

noncomputable section

open Geo0701.WeakLaplacianSpec
  (ChartType ChartDomainType LocallyLipschitzType IsTestType IsWeakGradientType
   TestPairingType WeakLaplacianType ChartDensityType CoefficientMatrixType CoefficientOperatorType)

@[inherit_doc WeakLaplacianSpec.chart]
def chart : ChartType := @WeakLaplacianSpec.chart

@[inherit_doc WeakLaplacianSpec.chartDomain]
def chartDomain : ChartDomainType := @WeakLaplacianSpec.chartDomain

@[inherit_doc WeakLaplacianSpec.locallyLipschitz]
def locallyLipschitz : LocallyLipschitzType := @WeakLaplacianSpec.locallyLipschitz

@[inherit_doc WeakLaplacianSpec.isTest]
def isTest : IsTestType := @WeakLaplacianSpec.isTest

@[inherit_doc WeakLaplacianSpec.isWeakGradient]
def isWeakGradient : IsWeakGradientType := @WeakLaplacianSpec.isWeakGradient

@[inherit_doc WeakLaplacianSpec.testPairing]
def testPairing : TestPairingType := @WeakLaplacianSpec.testPairing

@[inherit_doc WeakLaplacianSpec.weakLaplacianLE]
def weakLaplacianLE : WeakLaplacianType := @WeakLaplacianSpec.weakLaplacianLE

@[inherit_doc WeakLaplacianSpec.weakLaplacianEq]
def weakLaplacianEq : WeakLaplacianType := @WeakLaplacianSpec.weakLaplacianEq

@[inherit_doc WeakLaplacianSpec.chartDensity]
def chartDensity : ChartDensityType := @WeakLaplacianSpec.chartDensity

@[inherit_doc WeakLaplacianSpec.coefficientMatrix]
def coefficientMatrix : CoefficientMatrixType := @WeakLaplacianSpec.coefficientMatrix

@[inherit_doc WeakLaplacianSpec.coefficientOperator]
def coefficientOperator : CoefficientOperatorType := @WeakLaplacianSpec.coefficientOperator

end

end Geo0701.WeakLaplacian
