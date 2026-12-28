import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Partition
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Partitions

namespace JointTopology.Partition
open SmoothManifolds
universe u v

theorem smoothPartition_conditional : Contracts.smoothPartitionType.{u,v} := by
  intro n a M inst S ι U hU hcover
  obtain ⟨ρ, ⟨hs, hn, hf, hsum⟩, hsub⟩ := exists_smooth_partition S U hU hcover
  refine ⟨ρ, hs, fun i x => ⟨hn i x, ?_⟩, hf, hsum, hsub⟩
  classical
  have fin := hf.point_finite x
  have total := hsum x
  rw [finsum_eq_sum_of_support_subset _ (s := insert i fin.toFinset) ?_] at total
  · exact (Finset.single_le_sum (f := fun j => ρ j x)
      (fun j _ => hn j x) (Finset.mem_insert_self i fin.toFinset)).trans total.le
  · intro j hj
    exact Finset.mem_insert_of_mem (fin.mem_toFinset.mpr (subset_closure hj))

theorem smoothCutoff_conditional : Contracts.smoothCutoffType.{u} := by
  intro n a M inst S A U hA hU hAU
  exact exists_smooth_cutoff S A U hA hU hAU

theorem compactSmoothCutoff_conditional : Contracts.compactSmoothCutoffType.{u} := by
  intro n a M inst S A U hA hU hAU
  obtain ⟨χ, ⟨hs, hr, he, hu⟩, hc⟩ :=
    exists_compactly_supported_smooth_cutoff S A U hA hU hAU
  exact ⟨χ, hs, hr, he, hu, hc⟩

end JointTopology.Partition

universe v8_closure_3f9119c3791d1705_u0 v8_closure_3f9119c3791d1705_u1
theorem _root_.«JointTopology».«Partition».«compactSmoothCutoff» : _root_.«JointTopology».«Contracts».«compactSmoothCutoffType».{v8_closure_3f9119c3791d1705_u0} :=
  @_root_.«JointTopology».«Partition».«compactSmoothCutoff_conditional».{v8_closure_3f9119c3791d1705_u0}
theorem _root_.«JointTopology».«Partition».«smoothCutoff» : _root_.«JointTopology».«Contracts».«smoothCutoffType».{v8_closure_3f9119c3791d1705_u0} :=
  @_root_.«JointTopology».«Partition».«smoothCutoff_conditional».{v8_closure_3f9119c3791d1705_u0}
theorem _root_.«JointTopology».«Partition».«smoothPartition» : _root_.«JointTopology».«Contracts».«smoothPartitionType».{v8_closure_3f9119c3791d1705_u0, v8_closure_3f9119c3791d1705_u1} :=
  @_root_.«JointTopology».«Partition».«smoothPartition_conditional».{v8_closure_3f9119c3791d1705_u0, v8_closure_3f9119c3791d1705_u1}
