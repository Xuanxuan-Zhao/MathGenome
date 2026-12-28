import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages

open Set P202.Cellular P202.Topology.CellularApproximation
open KTheoryFoundations.RelativeObstructionStages
universe u v

namespace JointTopology

theorem relativeCellularApproximation_conditional :
    HCellApproxSpec.relativeCellularApproximation.{u,v} :=
  P202.Topology.cellularApproximation.{u,v}

theorem diskIntoRelativeSkeleton_conditional :
    HCellApproxSpec.diskIntoRelativeSkeleton.{u} := by
  intro X _ _ A hA n
  obtain ⟨L, rfl⟩ := hA
  have he : (withSkeletonLT L (n + 1)).carrier = L.carrier ∪ skeleton X n := by
    rw [withSkeletonLT_carrier, P202.Topology.skeletonIndexing n]
  have hs : skeletonLT X (n + 1) ⊆ (withSkeletonLT L (n + 1)).carrier := by
    rw [withSkeletonLT_carrier]
    exact subset_union_right
  rw [← he]
  exact subcomplexCompressesDisksThrough _ n hs

theorem diskIntoSkeleton_conditional : HCellApproxSpec.diskIntoSkeleton.{u} := by
  intro X _ _ n
  let L : Subcomplex X := { cells := fun _ => ∅, contains_closures := by simp }
  have hL : CWSpec.pair X ∅ := ⟨L, by simp [Subcomplex.carrier, L]⟩
  simpa only [empty_union] using diskIntoRelativeSkeleton_conditional ∅ hL n

end JointTopology

universe v8_closure_23c2582a951adc93_u0 v8_closure_23c2582a951adc93_u1
theorem _root_.«JointTopology».«diskIntoRelativeSkeleton» : _root_.«JointTopology».«HCellApproxSpec».«diskIntoRelativeSkeleton».{v8_closure_23c2582a951adc93_u0} :=
  @_root_.«JointTopology».«diskIntoRelativeSkeleton_conditional».{v8_closure_23c2582a951adc93_u0}
theorem _root_.«JointTopology».«diskIntoSkeleton» : _root_.«JointTopology».«HCellApproxSpec».«diskIntoSkeleton».{v8_closure_23c2582a951adc93_u0} :=
  @_root_.«JointTopology».«diskIntoSkeleton_conditional».{v8_closure_23c2582a951adc93_u0}
theorem _root_.«JointTopology».«relativeCellularApproximation» : _root_.«JointTopology».«HCellApproxSpec».«relativeCellularApproximation».{v8_closure_23c2582a951adc93_u0, v8_closure_23c2582a951adc93_u1} :=
  @_root_.«JointTopology».«relativeCellularApproximation_conditional».{v8_closure_23c2582a951adc93_u0, v8_closure_23c2582a951adc93_u1}
