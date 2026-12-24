import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MPreGerm
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MPreGermMarkedInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MPreGermInverseLimit

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MPreGermMarkedInverse
namespace YeChenExp

open Specs.YeChenExp

/-- The marked inverse disks give the preliminary germ along the original ultrafilter. -/
theorem vanishing_width_preliminary_germ_conditional
    (markedInverse : MPreGermMarkedInverse.vanishing_width_marked_inverse_type) :
    MPreGerm.vanishing_width_preliminary_germ_type := by
  intro c μ Γ U r m x q ζ history
  obtain ⟨T, w, ρ, J, hw, hρ, hlags, ha, hb, hderiv, hbranch⟩ :=
    markedInverse c μ Γ U r m x q ζ history
  obtain ⟨η, G, hη, hgerm⟩ :=
    germ_of_uniform_inverse U (Scales.rescaledIterate c r T) J _ _ ζ ρ hρ ha hb hderiv hbranch
  exact ⟨T, w, η, G, hw, hη, hlags, hb, hgerm⟩

end YeChenExp

theorem _root_.«YeChenExp».«vanishing_width_preliminary_germ» : _root_.«Specs».«YeChenExp».«MPreGerm».«vanishing_width_preliminary_germ_type» :=
  @_root_.«YeChenExp».«vanishing_width_preliminary_germ_conditional» (@_root_.«YeChenExp».«vanishing_width_marked_inverse»)
