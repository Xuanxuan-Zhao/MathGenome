import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CutData

namespace JointFoundations.FND01.CutData

-- Keep the carrier and raw operations shared with downstream specifications.
abbrev IsRatCut := JointFoundations.FND01.IsRatCut
abbrev D := JointFoundations.FND01.D
abbrev cutLE := JointFoundations.FND01.cutLE
abbrev lowerCut := @JointFoundations.FND01.lowerCut
abbrev ratCut := JointFoundations.FND01.ratCut
abbrev cutZero := JointFoundations.FND01.cutZero
abbrev cutOne := JointFoundations.FND01.cutOne
abbrev cutAdd := JointFoundations.FND01.cutAdd
abbrev cutNeg := JointFoundations.FND01.cutNeg
abbrev cutMulNonneg := JointFoundations.FND01.cutMulNonneg
abbrev cutInvPos := JointFoundations.FND01.cutInvPos
noncomputable abbrev cutMul := JointFoundations.FND01.cutMul
noncomputable abbrev cutInv := JointFoundations.FND01.cutInv

example (A B : D) : cutLE A B ↔ A ≤ B := Iff.rfl

example : cutInv cutZero = cutZero := by
  simp [cutInv, JointFoundations.FND01.cutInv]

end JointFoundations.FND01.CutData
