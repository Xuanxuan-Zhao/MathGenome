import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRelativeComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimAlignment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimAlignment
namespace JointTopology.RelativeTrace

universe u

/-- Birth and cap have empty rim. In positive dimensions alignment may change
the presentations, but the two cobordisms retain their marked end maps. -/
theorem comparison_conditional (align : rimAlignmentType.{u}) : comparisonType.{u} := by
  intro d k q L M a E C V T hkeep hinsert
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact wallExtension V T hkeep hinsert (.inl hk)
  rcases Nat.eq_zero_or_pos q with hq | hq
  · exact wallExtension V T hkeep hinsert (.inr (.inl hq))
  obtain ⟨V', T', hkeep', hinsert', hsmooth⟩ := align hk hq V T hkeep hinsert
  exact wallExtension V' T' hkeep' hinsert' (.inr (.inr hsmooth))

end JointTopology.RelativeTrace

universe v8_closure_b93dc19589fe6755_u0
theorem _root_.«JointTopology».«RelativeTrace».«comparison» : _root_.«JointTopology».«RelativeTrace».«comparisonType».{v8_closure_b93dc19589fe6755_u0} :=
  @_root_.«JointTopology».«RelativeTrace».«comparison_conditional».{v8_closure_b93dc19589fe6755_u0} (@_root_.«JointTopology».«RelativeTrace».«rimAlignment».{v8_closure_b93dc19589fe6755_u0})
