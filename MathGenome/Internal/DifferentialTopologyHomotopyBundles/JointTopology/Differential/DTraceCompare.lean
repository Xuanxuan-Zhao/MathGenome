import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceRimFit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceSigned
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceReduction

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceRimFit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceSigned
namespace JointTopology.TraceCompare
open Resolution
universe u

/-- Compare two roundings relative to the protected boundary components.
A cap needs no change at the rim, but still requires gluing along its wall. -/
theorem compareAttachments_conditional
    (fitRim : rimFitType.{u}) (correctWall : signedCorrectionsType.{u}) :
    compareType.{u} := by
  intro d k q W Y Z hW B bd cl a S T ha hS hT
  let _ : CompactSpace W.X := hW
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact compareBirth B hk S T
  have initial : ∃ A : Pieces W a, A.base '' B = B ∧ ∃ δ > 0, FitsRim S T A δ := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · exact ⟨unchanged W a, Set.image_id B, cap_fit S T hq⟩
    · exact fitRim B bd cl S T ha hS hT hk hq
  obtain ⟨A, mark, δ, hδ, fit⟩ := initial
  obtain ⟨β, hβ, hlt, corrections⟩ := correctWall bd cl S T ha hS hT hk A mark hδ fit
  exact compare_local S T bd cl ha A mark hβ hlt fit corrections

end JointTopology.TraceCompare

universe v8_closure_8f3befb675f7c6a9_u0
theorem _root_.«JointTopology».«TraceCompare».«compareAttachments» : _root_.«JointTopology».«TraceCompare».«compareType».{v8_closure_8f3befb675f7c6a9_u0} :=
  @_root_.«JointTopology».«TraceCompare».«compareAttachments_conditional».{v8_closure_8f3befb675f7c6a9_u0} (@_root_.«JointTopology».«TraceCompare».«Resolution».«rimFit».{v8_closure_8f3befb675f7c6a9_u0}) (@_root_.«JointTopology».«TraceCompare».«Resolution».«signedCorrections».{v8_closure_8f3befb675f7c6a9_u0})
