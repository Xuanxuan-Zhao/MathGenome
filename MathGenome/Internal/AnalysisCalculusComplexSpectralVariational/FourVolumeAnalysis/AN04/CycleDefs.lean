import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.WindingIndex
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.DiskCauchyFormula

noncomputable section
namespace FourVolumeAnalysis.AN04.CycleDefs

abbrev ComplexPath : Specs.FourVolumeAnalysis.AN04.CycleDefs.ComplexPath_type :=
  D12Complex.PathsChains.ComplexPath

abbrev pathTrace : Specs.FourVolumeAnalysis.AN04.CycleDefs.pathTrace_type :=
  D12Complex.PathsChains.pathTrace

abbrev pathSource : Specs.FourVolumeAnalysis.AN04.CycleDefs.pathSource_type :=
  D12Complex.PathsChains.pathSource

abbrev pathTarget : Specs.FourVolumeAnalysis.AN04.CycleDefs.pathTarget_type :=
  D12Complex.PathsChains.pathTarget

abbrev IsClosedPath : Specs.FourVolumeAnalysis.AN04.CycleDefs.IsClosedPath_type :=
  D12Complex.PathsChains.IsClosedPath

abbrev C1Partition : Specs.FourVolumeAnalysis.AN04.CycleDefs.C1Partition_type :=
  D12Complex.PathsChains.C1Partition

abbrev partitionPiece : Specs.FourVolumeAnalysis.AN04.CycleDefs.partitionPiece_type :=
  D12Complex.PathsChains.partitionPiece

abbrev partitionIntegral : Specs.FourVolumeAnalysis.AN04.CycleDefs.partitionIntegral_type :=
  D12Complex.PathsChains.partitionIntegral

abbrev IsPiecewiseC1 : Specs.FourVolumeAnalysis.AN04.CycleDefs.IsPiecewiseC1_type :=
  D12Complex.PathsChains.IsPiecewiseC1

abbrev PiecewiseC1Path : Specs.FourVolumeAnalysis.AN04.CycleDefs.PiecewiseC1Path_type :=
  D12Complex.PathsChains.PiecewiseC1Path

abbrev piecewisePath : Specs.FourVolumeAnalysis.AN04.CycleDefs.piecewisePath_type :=
  D12Complex.PathsChains.piecewisePath

abbrev piecewiseTrace : Specs.FourVolumeAnalysis.AN04.CycleDefs.piecewiseTrace_type :=
  D12Complex.PathsChains.piecewiseTrace

abbrev IsClosedPiecewisePath : Specs.FourVolumeAnalysis.AN04.CycleDefs.IsClosedPiecewisePath_type :=
  D12Complex.PathsChains.IsClosedPiecewisePath

abbrev chosenPartition : Specs.FourVolumeAnalysis.AN04.CycleDefs.chosenPartition_type :=
  D12Complex.PathsChains.chosenPartition

abbrev contourIntegral : Specs.FourVolumeAnalysis.AN04.CycleDefs.contourIntegral_type :=
  D12Complex.PathsChains.contourIntegral

abbrev IntegralChain : Specs.FourVolumeAnalysis.AN04.CycleDefs.IntegralChain_type :=
  D12Complex.PathsChains.IntegralChain

abbrev chainTrace : Specs.FourVolumeAnalysis.AN04.CycleDefs.chainTrace_type :=
  D12Complex.PathsChains.chainTrace

abbrev chainIntegral : Specs.FourVolumeAnalysis.AN04.CycleDefs.chainIntegral_type :=
  D12Complex.PathsChains.chainIntegral

abbrev IsCycle : Specs.FourVolumeAnalysis.AN04.CycleDefs.IsCycle_type :=
  D12Complex.PathsChains.IsCycle

abbrev IntegralCycle : Specs.FourVolumeAnalysis.AN04.CycleDefs.IntegralCycle_type :=
  D12Complex.PathsChains.IntegralCycle

abbrev cycleChain : Specs.FourVolumeAnalysis.AN04.CycleDefs.cycleChain_type :=
  D12Complex.PathsChains.cycleChain

abbrev cycleTrace : Specs.FourVolumeAnalysis.AN04.CycleDefs.cycleTrace_type :=
  D12Complex.PathsChains.cycleTrace

abbrev cycleIntegral : Specs.FourVolumeAnalysis.AN04.CycleDefs.cycleIntegral_type :=
  D12Complex.PathsChains.cycleIntegral

abbrev cycleIndex : Specs.FourVolumeAnalysis.AN04.CycleDefs.cycleIndex_type :=
  D12Complex.WindingIndex.cycleIndex

abbrev circlePath : Specs.FourVolumeAnalysis.AN04.CycleDefs.circlePath_type :=
  D12Complex.DiskCauchyFormula.circlePath

theorem index_eq_integral (Γ : D12Complex.IntegralCycle) (b : ℂ)
    (hb : b ∉ Γ.trace) :
    Γ.index b = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      Γ.integral (fun z => 1 / (z - b)) :=
  D12Complex.IntegralCycle.index_eq_integral Γ b hb

end FourVolumeAnalysis.AN04.CycleDefs
