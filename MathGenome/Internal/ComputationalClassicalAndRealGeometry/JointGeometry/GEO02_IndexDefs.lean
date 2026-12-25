import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_IndexDefs

/-! Public interface for the shared univariate index and query definitions. -/

namespace JointGeometry.GEO02_IndexDefs

open Specs.JointGeometry.GEO02_IndexDefs

noncomputable section

@[inherit_doc Specs.JointGeometry.GEO02_IndexDefs.signedRemainders]
abbrev signedRemainders : signedRemaindersType :=
  Specs.JointGeometry.GEO02_IndexDefs.signedRemainders

@[inherit_doc Specs.JointGeometry.GEO02_IndexDefs.endpointFilter]
abbrev endpointFilter : endpointFilterType :=
  Specs.JointGeometry.GEO02_IndexDefs.endpointFilter

@[inherit_doc Specs.JointGeometry.GEO02_IndexDefs.eventualSign]
abbrev eventualSign : eventualSignType :=
  Specs.JointGeometry.GEO02_IndexDefs.eventualSign

@[inherit_doc Specs.JointGeometry.GEO02_IndexDefs.oneSidedVariation]
abbrev oneSidedVariation : oneSidedVariationType :=
  Specs.JointGeometry.GEO02_IndexDefs.oneSidedVariation

@[inherit_doc Specs.JointGeometry.GEO02_IndexDefs.infinitySign]
abbrev infinitySign : infinitySignType :=
  Specs.JointGeometry.GEO02_IndexDefs.infinitySign

@[inherit_doc Specs.JointGeometry.GEO02_IndexDefs.localIndex]
abbrev localIndex : localIndexType :=
  Specs.JointGeometry.GEO02_IndexDefs.localIndex

@[inherit_doc Specs.JointGeometry.GEO02_IndexDefs.interiorRoots]
abbrev interiorRoots : interiorRootsType :=
  Specs.JointGeometry.GEO02_IndexDefs.interiorRoots

@[inherit_doc Specs.JointGeometry.GEO02_IndexDefs.cauchyIndex]
abbrev cauchyIndex : cauchyIndexType :=
  Specs.JointGeometry.GEO02_IndexDefs.cauchyIndex

@[inherit_doc Specs.JointGeometry.GEO02_IndexDefs.tarskiQuery]
abbrev tarskiQuery : tarskiQueryType :=
  Specs.JointGeometry.GEO02_IndexDefs.tarskiQuery

end
end JointGeometry.GEO02_IndexDefs
