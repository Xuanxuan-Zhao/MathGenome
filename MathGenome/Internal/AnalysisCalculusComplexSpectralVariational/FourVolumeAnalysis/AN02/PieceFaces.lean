import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.PieceFaces

noncomputable section
namespace FourVolumeAnalysis.AN02.PieceFaces
open Specs.FourVolumeAnalysis.AN02.PieceFaces

abbrev Face : FaceType := @FaceValue
abbrev CellDisplay : CellDisplayType := @CellDisplayValue
abbrev RegularDisplay : RegularDisplayType := @RegularDisplayValue
abbrev ManifoldDisplay : ManifoldDisplayType := @ManifoldDisplayValue
abbrev Piece : PieceType := @PieceValue
abbrev Family : FamilyType := @FamilyValue
abbrev Occurrence : OccurrenceType := @OccurrenceValue
abbrev faceAt : faceAtType := @faceAtValue
abbrev weightAt : weightAtType := @weightAtValue
abbrev Directed : DirectedType := @DirectedValue
abbrev Matched : MatchedType := @MatchedValue
abbrev Outer : OuterType := @OuterValue
abbrev Assembly : AssemblyType := @AssemblyValue
abbrev pairing : pairingType := @pairingValue

theorem pairing_involutive : pairing_involutiveType := by
  intro d n A B D i
  obtain ⟨x, rfl⟩ := D.index.surjective i
  rcases x with t | ⟨p, b⟩
  · simp [Model.pairing]
  · cases b <;> simp [Model.pairing]

theorem pairing_fixed : pairing_fixedType := by
  intro d n A B D i
  obtain ⟨x, rfl⟩ := D.index.surjective i
  rcases x with t | ⟨p, b⟩
  · simp [Model.pairing]
  · cases b <;> simp [Model.pairing]

end FourVolumeAnalysis.AN02.PieceFaces
