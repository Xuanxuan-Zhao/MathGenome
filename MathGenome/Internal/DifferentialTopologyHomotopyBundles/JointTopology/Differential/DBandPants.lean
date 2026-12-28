import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBPantsTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBPantsSmooth

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBPantsSmooth
namespace JointTopology.Bands
universe u

/-- Keep the gluing and its smooth structure fixed. Only the cylinder
parametrization of the capped pair of pants needs to be chosen anew. -/
theorem classifyPants_conditional (hSmooth : smoothAnnulusType.{u}) :
    classifyPantsType.{u} := by
  intro W Y a A hAnnuli hSep
  obtain ⟨D, e, he, hFace, hDisk, hRim, Z, k, S, hi, hj, hSeam, hBoundary, hCyl⟩ :=
    pantsTopology W Y a A hAnnuli hSep
  exact ⟨D, e, he, hFace, hDisk, hRim, Z, k, S, hi, hj, hSeam, hBoundary,
    hSmooth ⟨Z.Y, k, S⟩ hCyl⟩

end JointTopology.Bands

universe v8_closure_8318899b42632d2d_u0
theorem _root_.«JointTopology».«Bands».«classifyPants» : _root_.«JointTopology».«Bands».«classifyPantsType».{v8_closure_8318899b42632d2d_u0} :=
  @_root_.«JointTopology».«Bands».«classifyPants_conditional».{v8_closure_8318899b42632d2d_u0} (@_root_.«JointTopology».«Bands».«smoothAnnulus».{v8_closure_8318899b42632d2d_u0})
