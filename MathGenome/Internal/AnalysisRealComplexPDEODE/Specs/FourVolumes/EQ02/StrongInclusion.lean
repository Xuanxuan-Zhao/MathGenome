import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Inclusions
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Metric FourVolumes.EQ02
open scoped RealInnerProductSpace
namespace Specs.FourVolumes.EQ02.StrongInclusion


def forwardType : Prop :=
  ∀ {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)},
    IsClosed K → IsOpen U → K ⊆ U → CompactValuesOn U F → ConvexValuesOn U F →
    (∀ p ∈ U, ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
      ∀ y ∈ ball p r ∩ U, ∀ z ∈ ball p r ∩ U,
        hausdorffDist (F y) (F z) ≤ L * dist y z) →
    (∀ z ∈ frontier K, ∀ w ∈ F z, ∀ v, ExteriorNormal K z v → ⟪w, v⟫ ≤ 0) →
    InclusionPath U F I x →
    ∀ s ∈ I, x s ∈ K → ∀ t ∈ I, s ≤ t → x t ∈ K

end Specs.FourVolumes.EQ02.StrongInclusion
