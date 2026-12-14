import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SpaceCurveData

/-!
# Oriented space curve data

The implementation and downstream specifications share the definitions in
`Specs.Geo0701.SpaceCurveData`.
-/

open Set

namespace Geo0701.SpaceCurveData

abbrev Vec3 := Specs.Geo0701.SpaceCurveData.Vec3

abbrev Mat3 := Specs.Geo0701.SpaceCurveData.Mat3

noncomputable section

@[inherit_doc Specs.Geo0701.SpaceCurveData.IsDifferentiationInterval]
abbrev IsDifferentiationInterval := Specs.Geo0701.SpaceCurveData.IsDifferentiationInterval

abbrev SmoothOn := Specs.Geo0701.SpaceCurveData.SmoothOn

@[inherit_doc Specs.Geo0701.SpaceCurveData.CurveGermAt]
abbrev CurveGermAt := Specs.Geo0701.SpaceCurveData.CurveGermAt

@[inherit_doc Specs.Geo0701.SpaceCurveData.euclideanLength]
abbrev euclideanLength := Specs.Geo0701.SpaceCurveData.euclideanLength

@[inherit_doc Specs.Geo0701.SpaceCurveData.tangent]
abbrev tangent := Specs.Geo0701.SpaceCurveData.tangent

abbrev speed := Specs.Geo0701.SpaceCurveData.speed

abbrev IsRegularOn := Specs.Geo0701.SpaceCurveData.IsRegularOn

abbrev IsUnitSpeedOn := Specs.Geo0701.SpaceCurveData.IsUnitSpeedOn

@[inherit_doc Specs.Geo0701.SpaceCurveData.arcLength]
abbrev arcLength := Specs.Geo0701.SpaceCurveData.arcLength

abbrev arcCoordinate := Specs.Geo0701.SpaceCurveData.arcCoordinate

abbrev arcLengthInterval := Specs.Geo0701.SpaceCurveData.arcLengthInterval

@[inherit_doc Specs.Geo0701.SpaceCurveData.curvature]
abbrev curvature := Specs.Geo0701.SpaceCurveData.curvature

@[inherit_doc Specs.Geo0701.SpaceCurveData.normal]
abbrev normal := Specs.Geo0701.SpaceCurveData.normal

abbrev binormal := Specs.Geo0701.SpaceCurveData.binormal

abbrev torsion := Specs.Geo0701.SpaceCurveData.torsion

abbrev frameOfColumns := Specs.Geo0701.SpaceCurveData.frameOfColumns

abbrev frenetFrame := Specs.Geo0701.SpaceCurveData.frenetFrame

@[inherit_doc Specs.Geo0701.SpaceCurveData.frenetMatrix]
abbrev frenetMatrix := Specs.Geo0701.SpaceCurveData.frenetMatrix

abbrev IsPositiveOrthonormalFrame := Specs.Geo0701.SpaceCurveData.IsPositiveOrthonormalFrame

abbrev directMotion := Specs.Geo0701.SpaceCurveData.directMotion

abbrev IsDirectMotion := Specs.Geo0701.SpaceCurveData.IsDirectMotion

theorem uniqueDiffOn {I : Set ℝ} (hI : IsDifferentiationInterval I) : UniqueDiffOn ℝ I :=
  uniqueDiffOn_convex (convex_iff_ordConnected.mpr hI.1) hI.2

end

end Geo0701.SpaceCurveData
