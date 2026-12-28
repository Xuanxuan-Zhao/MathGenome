import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimIsotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimIsotopy
namespace JointTopology.RelativeTrace

/-- Compatible corrected coordinates let the reduction choose a common
rounding width and rebuild equally marked traces on the two fixed cobordisms. -/
theorem rimAlignment_conditional.{u} (alignCorrected : Graph.alignCorrectedType.{u}) :
    rimAlignmentType.{u} :=
  Graph.reduction.{u} alignCorrected

end JointTopology.RelativeTrace

universe v8_closure_bb468deaee28a32c_u0
theorem _root_.«JointTopology».«RelativeTrace».«rimAlignment» : _root_.«JointTopology».«RelativeTrace».«rimAlignmentType».{v8_closure_bb468deaee28a32c_u0} :=
  @_root_.«JointTopology».«RelativeTrace».«rimAlignment_conditional».{v8_closure_bb468deaee28a32c_u0} (@_root_.«JointTopology».«RelativeTrace».«Graph».«alignCorrected».{v8_closure_bb468deaee28a32c_u0})
