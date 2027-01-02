import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceData

noncomputable section
namespace IndexGeometry.AN10.TraceData
universe u v

abbrev Cone : Spec.ConeType.{u} := @Spec.Cone.{u}
abbrev IsTrace : Spec.IsTraceType.{u} := @Spec.IsTrace.{u}
abbrev IsFaithful : Spec.IsFaithfulType.{u} := @Spec.IsFaithful.{u}
abbrev IsSemifinite : Spec.IsSemifiniteType.{u} := @Spec.IsSemifinite.{u}
abbrev IsNormal : Spec.IsNormalType.{u} := @Spec.IsNormal.{u,v}
abbrev finiteSubsumSup : Spec.finiteSubsumSupType.{v} := Spec.finiteSubsumSup.{v}
abbrev IsTracialState : Spec.IsTracialStateType.{u} := Spec.IsTracialState.{u}

end IndexGeometry.AN10.TraceData
