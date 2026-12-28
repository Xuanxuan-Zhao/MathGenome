import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimIsotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimSmoothing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimAmbient
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimTransfer

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimAmbient
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimSmoothing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimTransfer
namespace JointTopology.RelativeTrace.Graph
universe u

/-- Transfer the ambient strip model to an end isotopy with the prescribed
endpoint, then use this smoothing result to align the corrected traces. -/
theorem alignCorrected_conditional
    (ambientMotion : Strip.ambientMotionType.{u})
    (align : alignmentOfSmoothingType.{u})
    (transfer : Strip.transferMotionType.{u}) : alignCorrectedType.{u} := by
  refine align ?_
  intro d k q L M a R B hf
  obtain ⟨ρ, f, hpos, hwidth, start, finish, outside, inside⟩ := ambientMotion B hf
  exact transfer B hf ρ f hpos hwidth start finish outside inside

end JointTopology.RelativeTrace.Graph

universe v8_closure_73abb7582b1a526e_u0
theorem _root_.«JointTopology».«RelativeTrace».«Graph».«alignCorrected» : _root_.«JointTopology».«RelativeTrace».«Graph».«alignCorrectedType».{v8_closure_73abb7582b1a526e_u0} :=
  @_root_.«JointTopology».«RelativeTrace».«Graph».«alignCorrected_conditional».{v8_closure_73abb7582b1a526e_u0} (@_root_.«JointTopology».«RelativeTrace».«Graph».«Strip».«ambient_motion».{v8_closure_73abb7582b1a526e_u0}) (@_root_.«JointTopology».«RelativeTrace».«Graph».«alignment_of_smoothing».{v8_closure_73abb7582b1a526e_u0}) (@_root_.«JointTopology».«RelativeTrace».«Graph».«Strip».«transfer_motion».{v8_closure_73abb7582b1a526e_u0})
