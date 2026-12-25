import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Realization

/-!
# Projective configuration realization interface

The shared definitions are in the independent Specs so that the polynomial
translation and the geometric constructions can use the same configuration.
-/

namespace JointGeometry.Realization

abbrev Coordinates := RealizationSpec.Coordinates
abbrev NonzeroCoordinates := RealizationSpec.NonzeroCoordinates
abbrev Point := RealizationSpec.Point
abbrev Line := RealizationSpec.Line

@[inherit_doc RealizationSpec.pointOfCoordinates]
abbrev pointOfCoordinates := @RealizationSpec.pointOfCoordinates

@[inherit_doc RealizationSpec.lineOfCoordinates]
noncomputable abbrev lineOfCoordinates := @RealizationSpec.lineOfCoordinates

@[inherit_doc RealizationSpec.includeCoordinates]
abbrev includeCoordinates := @RealizationSpec.includeCoordinates

@[inherit_doc RealizationSpec.Incident]
abbrev Incident := @RealizationSpec.Incident

@[inherit_doc RealizationSpec.Configuration]
abbrev Configuration := @RealizationSpec.Configuration

@[inherit_doc RealizationSpec.Assignment]
abbrev Assignment := @RealizationSpec.Assignment

@[inherit_doc RealizationSpec.IsRealization]
abbrev IsRealization := @RealizationSpec.IsRealization

@[inherit_doc RealizationSpec.OrientedChart]
abbrev OrientedChart := RealizationSpec.OrientedChart

@[inherit_doc RealizationSpec.IsNormalizedRepresentative]
abbrev IsNormalizedRepresentative := @RealizationSpec.IsNormalizedRepresentative

@[inherit_doc RealizationSpec.HasOrientation]
abbrev HasOrientation := @RealizationSpec.HasOrientation

@[inherit_doc RealizationSpec.OrientationConstraint]
abbrev OrientationConstraint := RealizationSpec.OrientationConstraint

@[inherit_doc RealizationSpec.IsOrientedRealization]
abbrev IsOrientedRealization := @RealizationSpec.IsOrientedRealization

end JointGeometry.Realization
