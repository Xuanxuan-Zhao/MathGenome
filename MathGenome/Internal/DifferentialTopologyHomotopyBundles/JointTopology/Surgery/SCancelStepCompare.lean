import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelStepCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelRimAlignment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelWallComparison

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelRimAlignment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelWallComparison
namespace JointTopology.Cancellation.StepCompare

universe u

/-- Align the two rim charts for the given framed attachment, then use that
alignment to compare the rounded cobordisms relative to the incoming end. -/
theorem compare_conditional (hRim : alignRimType.{u}) (hWall : compareAlignedType.{u}) :
    compareType.{u} := by
  intro d k q _ _ A M P₁ P₂ D E₁ E₂ c N T₁ T₂ h₁ h₂
  exact hWall c N T₁ T₂ h₁ h₂ (hRim c N T₁ T₂ h₁ h₂)

end JointTopology.Cancellation.StepCompare

universe v8_closure_ae93b94596b14987_u0
theorem _root_.«JointTopology».«Cancellation».«StepCompare».«compare» : _root_.«JointTopology».«Cancellation».«StepCompare».«compareType».{v8_closure_ae93b94596b14987_u0} :=
  @_root_.«JointTopology».«Cancellation».«StepCompare».«compare_conditional».{v8_closure_ae93b94596b14987_u0} (@_root_.«JointTopology».«Cancellation».«StepCompare».«alignRim».{v8_closure_ae93b94596b14987_u0}) (@_root_.«JointTopology».«Cancellation».«StepCompare».«compareAligned».{v8_closure_ae93b94596b14987_u0})
