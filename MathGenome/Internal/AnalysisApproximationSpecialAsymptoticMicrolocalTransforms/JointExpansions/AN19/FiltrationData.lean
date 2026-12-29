import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FiltrationData

noncomputable section
universe u
namespace JointExpansions.AN19

-- Use the same section and germ tests in all downstream filtered constructions.
abbrev Pieces := @FiltrationSpec.Pieces.{u}
abbrev inPieceAt := @FiltrationSpec.inPieceAt.{u}
abbrev filteredOn := @FiltrationSpec.filteredOn.{u}
abbrev shiftedOrder := @FiltrationSpec.shiftedOrder.{u}
abbrev generatedPieces := @FiltrationSpec.generatedPieces.{u}
abbrev submodulePieces := @FiltrationSpec.submodulePieces.{u}
abbrev quotientPieces := @FiltrationSpec.quotientPieces.{u}
abbrev generatesGraded := @FiltrationSpec.generatesGraded.{u}
abbrev gradedLocallyFG := @FiltrationSpec.gradedLocallyFG.{u}
abbrev goodOn := @FiltrationSpec.goodOn.{u}
abbrev annihilatesGradedAt := @FiltrationSpec.annihilatesGradedAt.{u}
abbrev symbolVanishes := @FiltrationSpec.symbolVanishes.{u}
abbrev characteristicSet := @FiltrationSpec.characteristicSet.{u}

end JointExpansions.AN19
