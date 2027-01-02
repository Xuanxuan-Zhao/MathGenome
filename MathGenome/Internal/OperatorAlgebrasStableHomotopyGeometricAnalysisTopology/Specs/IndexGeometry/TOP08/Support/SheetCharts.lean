import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.IntersectionSheets
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DChartSign

namespace IndexGeometry.TOP08.SheetChartsSpec
open GEO12 Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec JointTopology
open scoped Topology

def preferred : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (b : M) (o : GEO12.Orientation M)
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] (f : C(X,Total b)),
    Set.range f ⊆ interiorLift b →
    T2Space (Total b) ∧
    ∃ e : X → OpenPartialHomeomorph (Total b) (E M.dim),
      (∀ x, f x ∈ (e x).source) ∧
      (∀ x, ∀ᶠ t in 𝓝 (f x), e x t = extChartAt M.model (down (f x)) (down t)) ∧
      ∀ x, ∀ᶠ z in 𝓝 x,
        ∃ (F : E M.dim → E M.dim) (A : E M.dim ≃L[ℝ] E M.dim),
          ChartSignSpec.Germ F A ∧
          (∀ᶠ v in 𝓝 (0 : E M.dim),
            (e x).symm (v + e x (f z)) = (e z).symm (F v + e z (f z))) ∧
          let D := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)
          chartSign o (down (f x)) =
            LinearSignSpec.sign ((D.trans A).trans D.symm) * chartSign o (down (f z))

end IndexGeometry.TOP08.SheetChartsSpec
