import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.WindingIndex
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.DiskCauchyFormula

/-! AN04, Chapter 1. These specifications retain the D12 interval paths,
finite partitions and signed chains. Only paths with nonzero coefficient
enter the trace or the closedness test. The circle uses increasing angle
from 0 to 2π. The index formula is meaningful off the trace. -/

noncomputable section
namespace Specs.FourVolumeAnalysis.AN04.CycleDefs

def ComplexPath_type := _root_.Specs.D12Complex.Ch03.PathsChains.ComplexPath_type
def ComplexPath_value : ComplexPath_type := _root_.Specs.D12Complex.Ch03.PathsChains.ComplexPath_value

def pathTrace_type := _root_.Specs.D12Complex.Ch03.PathsChains.pathTrace_type
def pathTrace_value : pathTrace_type := _root_.Specs.D12Complex.Ch03.PathsChains.pathTrace_value

def pathSource_type := _root_.Specs.D12Complex.Ch03.PathsChains.pathSource_type
def pathSource_value : pathSource_type := _root_.Specs.D12Complex.Ch03.PathsChains.pathSource_value

def pathTarget_type := _root_.Specs.D12Complex.Ch03.PathsChains.pathTarget_type
def pathTarget_value : pathTarget_type := _root_.Specs.D12Complex.Ch03.PathsChains.pathTarget_value

def IsClosedPath_type := _root_.Specs.D12Complex.Ch03.PathsChains.IsClosedPath_type
def IsClosedPath_value : IsClosedPath_type := _root_.Specs.D12Complex.Ch03.PathsChains.IsClosedPath_value

def C1Partition_type := _root_.Specs.D12Complex.Ch03.PathsChains.C1Partition_type
def C1Partition_value : C1Partition_type := _root_.Specs.D12Complex.Ch03.PathsChains.C1Partition_value

def partitionPiece_type := _root_.Specs.D12Complex.Ch03.PathsChains.partitionPiece_type
def partitionPiece_value : partitionPiece_type := _root_.Specs.D12Complex.Ch03.PathsChains.partitionPiece_value

def partitionIntegral_type := _root_.Specs.D12Complex.Ch03.PathsChains.partitionIntegral_type
def partitionIntegral_value : partitionIntegral_type := _root_.Specs.D12Complex.Ch03.PathsChains.partitionIntegral_value

def IsPiecewiseC1_type := _root_.Specs.D12Complex.Ch03.PathsChains.IsPiecewiseC1_type
def IsPiecewiseC1_value : IsPiecewiseC1_type := _root_.Specs.D12Complex.Ch03.PathsChains.IsPiecewiseC1_value

def PiecewiseC1Path_type := _root_.Specs.D12Complex.Ch03.PathsChains.PiecewiseC1Path_type
def PiecewiseC1Path_value : PiecewiseC1Path_type := _root_.Specs.D12Complex.Ch03.PathsChains.PiecewiseC1Path_value

def piecewisePath_type := _root_.Specs.D12Complex.Ch03.PathsChains.piecewisePath_type
def piecewisePath_value : piecewisePath_type := _root_.Specs.D12Complex.Ch03.PathsChains.piecewisePath_value

def piecewiseTrace_type := _root_.Specs.D12Complex.Ch03.PathsChains.piecewiseTrace_type
def piecewiseTrace_value : piecewiseTrace_type := _root_.Specs.D12Complex.Ch03.PathsChains.piecewiseTrace_value

def IsClosedPiecewisePath_type := _root_.Specs.D12Complex.Ch03.PathsChains.IsClosedPiecewisePath_type
def IsClosedPiecewisePath_value : IsClosedPiecewisePath_type := _root_.Specs.D12Complex.Ch03.PathsChains.IsClosedPiecewisePath_value

def chosenPartition_type := _root_.Specs.D12Complex.Ch03.PathsChains.chosenPartition_type
def chosenPartition_value : chosenPartition_type := _root_.Specs.D12Complex.Ch03.PathsChains.chosenPartition_value

def contourIntegral_type := _root_.Specs.D12Complex.Ch03.PathsChains.contourIntegral_type
def contourIntegral_value : contourIntegral_type := _root_.Specs.D12Complex.Ch03.PathsChains.contourIntegral_value

def IntegralChain_type := _root_.Specs.D12Complex.Ch03.PathsChains.IntegralChain_type
def IntegralChain_value : IntegralChain_type := _root_.Specs.D12Complex.Ch03.PathsChains.IntegralChain_value

def chainTrace_type := _root_.Specs.D12Complex.Ch03.PathsChains.chainTrace_type
def chainTrace_value : chainTrace_type := _root_.Specs.D12Complex.Ch03.PathsChains.chainTrace_value

def chainIntegral_type := _root_.Specs.D12Complex.Ch03.PathsChains.chainIntegral_type
def chainIntegral_value : chainIntegral_type := _root_.Specs.D12Complex.Ch03.PathsChains.chainIntegral_value

def IsCycle_type := _root_.Specs.D12Complex.Ch03.PathsChains.IsCycle_type
def IsCycle_value : IsCycle_type := _root_.Specs.D12Complex.Ch03.PathsChains.IsCycle_value

def IntegralCycle_type := _root_.Specs.D12Complex.Ch03.PathsChains.IntegralCycle_type
def IntegralCycle_value : IntegralCycle_type := _root_.Specs.D12Complex.Ch03.PathsChains.IntegralCycle_value

def cycleChain_type := _root_.Specs.D12Complex.Ch03.PathsChains.cycleChain_type
def cycleChain_value : cycleChain_type := _root_.Specs.D12Complex.Ch03.PathsChains.cycleChain_value

def cycleTrace_type := _root_.Specs.D12Complex.Ch03.PathsChains.cycleTrace_type
def cycleTrace_value : cycleTrace_type := _root_.Specs.D12Complex.Ch03.PathsChains.cycleTrace_value

def cycleIntegral_type := _root_.Specs.D12Complex.Ch03.PathsChains.cycleIntegral_type
def cycleIntegral_value : cycleIntegral_type := _root_.Specs.D12Complex.Ch03.PathsChains.cycleIntegral_value

def cycleIndex_type := _root_.Specs.D12Complex.Ch04.WindingIndex.cycleIndex_type
def cycleIndex_value : cycleIndex_type := _root_.Specs.D12Complex.Ch04.WindingIndex.cycleIndex_value

def circlePath_type := _root_.Specs.D12Complex.Ch04.DiskCauchyFormula.circlePath_type
def circlePath_value : circlePath_type := _root_.Specs.D12Complex.Ch04.DiskCauchyFormula.circlePath_value

def index_eq_integral_type : Prop :=
  ∀ (Γ : D12Complex.IntegralCycle) (b : ℂ), b ∉ Γ.trace →
    Γ.index b = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      Γ.integral (fun z => 1 / (z - b))

end Specs.FourVolumeAnalysis.AN04.CycleDefs
