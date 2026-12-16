import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticLocal
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticFlat
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRowInversion
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSmallCompleted
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticReflectedBlocks
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticQuadraticKernel

namespace ShiftLimits.Analytic.Truncated.Spec

open OrdinaryV89

noncomputable section

def psiType := SexticRows.Spec.psiType
def psiValue : psiType := SexticRows.Spec.psiValue

def weightType := SexticRows.Spec.weightType
def weightValue : weightType := SexticRows.Spec.weightValue

def pType := SexticRows.Spec.pType
def pValue : pType := SexticRows.Spec.pValue

def tType := SexticRows.Spec.tType
def tValue : tType := SexticRows.Spec.tValue

/-- Proposition B.4 and its dual estimate used in the moment argument. -/
def truncatedEstimate : Prop := SexticLocal.Spec.truncatedEstimate
def dualEstimate : Prop := SexticLocal.Spec.dualEstimate

/-- The direct sextic bound and its application when a factor is large. -/
def flatEstimate : Prop := SexticFlat.Spec.flatStatement
def largeFactorEstimate : Prop := SexticFlat.Spec.largeFactorStatement

/-- The cube weight is completely multiplicative, including on common prime factors. -/
def weightNorm : Prop := SexticRowInversion.Spec.weightNormStatement
def weightOne : Prop := SexticRowInversion.Spec.weightOneStatement
def weightMul : Prop := SexticRowInversion.Spec.weightMulStatement

/-- Completion and inversion sum over all good cube factors. -/
def completion : Prop := SexticRowInversion.Spec.completedRowStatement
def mobiusInversion : Prop := SexticRowInversion.Spec.inversionStatement
def finiteSupport : Prop := SexticRowInversion.Spec.finiteSupportStatement

def reflection : Prop := SexticSingleRow.Spec.reflects tValue
def sharpEstimate : Prop := SexticSingleRow.Spec.sharpEstimateStatement
def reflectedBlocks : Prop := SexticReflectedBlocks.Spec.blocksStatement
def quadraticKernelEstimate : Prop := SexticQuadraticKernel.Spec.estimate

/-- The completed pairing estimate for the small cube factors. -/
def completedEstimate : Prop := SexticSmallCompleted.Spec.completedEstimate

end

end ShiftLimits.Analytic.Truncated.Spec
