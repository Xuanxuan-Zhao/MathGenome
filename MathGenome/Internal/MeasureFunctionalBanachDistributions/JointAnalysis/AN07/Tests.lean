import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests

/-! Transparent aliases for the P102 model shared by AN07 and AN11.
The topology on smooth functions uses the existing P102 instance. -/
noncomputable section
namespace JointAnalysis.AN07

abbrev Space := @P102.U4.Space

abbrev TestSpace := @P102.U4.TestSpace

abbrev FixedSupport := @P102.U4.FixedSupport

abbrev stageInclusion := @P102.U4.stageInclusion

abbrev zeroExtension := @P102.U4.zeroExtension

abbrev MultiIndex := @P102.U4.MultiIndex

abbrev multiPartial := @P102.U4.multiPartial

abbrev coordinateSupSeminorm := @P102.U4.coordinateSupSeminorm

abbrev SmoothFunctions := @P102.U4.SmoothFunctions

abbrev smoothSeminormFamily := @P102.U4.smoothSeminormFamily

abbrev smoothFunctionsTopology := @P102.U4.smoothFunctionsTopology

abbrev DistributionSpace := @P102.U4.DistributionSpace

abbrev relativeSupport := @P102.U4.relativeSupport

end JointAnalysis.AN07
