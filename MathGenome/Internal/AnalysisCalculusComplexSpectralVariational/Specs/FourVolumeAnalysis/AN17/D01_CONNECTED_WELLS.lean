import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Segment

namespace FourVolumeAnalysis.AN17.ConnectedWellsSpecs

def connectedWells : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {p : ℝ}, 1 < p →
    ∀ (L R : Gradient m n), L ≠ R →
      (∃ (a : State m) (ν : State n), R - L = rankOne a ν) →
      ∀ A, CellSpecs.value (fun X => Metric.infDist X ({L, R} : Set (Gradient m n)) ^ p) A =
        Metric.infDist A (segment ℝ L R) ^ p

end FourVolumeAnalysis.AN17.ConnectedWellsSpecs
