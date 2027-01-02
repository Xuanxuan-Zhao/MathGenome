import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StableData

/-! Stable matrix data for AN-10 §7.1. These aliases share the canonical
representatives and relations with the independent specifications. -/
noncomputable section
namespace IndexGeometry.AN10.StableData
universe u v

abbrev Mat : Spec.MatType.{u} := Spec.Mat
abbrev amplify : Spec.amplifyType.{u,v} := Spec.amplify
abbrev blocks : Spec.blocksType.{u} := Spec.blocks
abbrev blockSum : Spec.blockSumType.{u} := Spec.blockSum
abbrev flatten : Spec.flattenType.{u} := Spec.flatten
abbrev AugMat : Spec.AugMatType.{u} := Spec.AugMat
abbrev scalarPart : Spec.scalarPartType.{u} := Spec.scalarPart
abbrev scalarLift : Spec.scalarLiftType.{u} := Spec.scalarLift
abbrev Projection : Spec.ProjectionType.{u} := Spec.Projection
abbrev PartialIsometry : Spec.PartialIsometryType.{u} := Spec.PartialIsometry
abbrev Equivalent : Spec.EquivalentType.{u} := Spec.Equivalent
abbrev PathIn : Spec.PathInType.{u} := Spec.PathIn
abbrev RelativeUnitary : Spec.RelativeUnitaryType.{u} := Spec.RelativeUnitary
abbrev RelativeInvertible : Spec.RelativeInvertibleType.{u} := Spec.RelativeInvertible
abbrev zeroPad : Spec.zeroPadType.{u} := Spec.zeroPad
abbrev identityPad : Spec.identityPadType.{u} := Spec.identityPad
abbrev Projections : Spec.ProjectionsType.{u} := Spec.Projections
abbrev StableEquivalent : Spec.StableEquivalentType.{u} := Spec.StableEquivalent
abbrev StableProjectionPath : Spec.StableProjectionPathType.{u} := Spec.StableProjectionPath
abbrev Unitaries : Spec.UnitariesType.{u} := Spec.Unitaries
abbrev StableUnitaryPath : Spec.StableUnitaryPathType.{u} := Spec.StableUnitaryPath
abbrev Invertibles : Spec.InvertiblesType.{u} := Spec.Invertibles
abbrev StableInvertiblePath : Spec.StableInvertiblePathType.{u} := Spec.StableInvertiblePath

end IndexGeometry.AN10.StableData
