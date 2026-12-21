import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.PrincipalConnectionDefs

namespace GeoEleven

open Specs.GeoEleven.PrincipalConnectionDefs

set_option linter.checkUnivs false

@[inherit_doc Specs.GeoEleven.PrincipalConnectionDefs.IsPrincipalConnection]
abbrev IsPrincipalConnection : IsPrincipalConnectionType := @Specs.GeoEleven.PrincipalConnectionDefs.IsPrincipalConnection

@[inherit_doc PrincipalConnectionValue]
abbrev PrincipalConnection : PrincipalConnectionType := @PrincipalConnectionValue

@[inherit_doc horizontalSpaceValue]
noncomputable abbrev horizontalSpace : horizontalSpaceType := @horizontalSpaceValue

@[inherit_doc curvatureFormValue]
noncomputable abbrev principalCurvatureForm : curvatureFormType := @curvatureFormValue

theorem principalCurvatureForm_apply : curvatureForm_applyType := by
  intro EP EH _ _ _ _ _ P H _ _ _ _ _ _ eta p v
  rfl

end GeoEleven
