import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DWhitneyChart

/-! Product-framed Whitney disks and the separate isolation hypothesis of TOP02-5.4. -/
namespace JointTopology.DWhitneyChart
noncomputable section

abbrev times : Model.Contracts.timesType := @Model.times

abbrev disk : Model.Contracts.diskType := @Model.disk

abbrev alpha : Model.Contracts.alphaType := @Model.alpha

abbrev beta : Model.Contracts.betaType := @Model.beta

abbrev region : Model.Contracts.regionType := @Model.region

abbrev IsProfile : Model.Contracts.IsProfileType := @Model.IsProfile

abbrev IsBigon : Model.Contracts.IsBigonType := @Model.IsBigon

abbrev IsSmoothChart : Model.Contracts.IsSmoothChartType := @Model.IsSmoothChart

abbrev leftSheet : Model.Contracts.leftSheetType := @Model.leftSheet

abbrev rightSheet : Model.Contracts.rightSheetType := @Model.rightSheet

abbrev HasFraming : Model.Contracts.HasFramingType := @Model.HasFraming

abbrev IsProductFramedDisk : Model.Contracts.IsProductFramedDiskType := @Model.IsProductFramedDisk

abbrev IsLocalModel : Model.Contracts.IsLocalModelType := @Model.IsLocalModel

abbrev HasMarkedSheets : Model.Contracts.HasMarkedSheetsType := @Model.HasMarkedSheets

abbrev NoOtherBranches : Model.Contracts.NoOtherBranchesType := @Model.NoOtherBranches

/-- The strict sign conditions rule out every further crossing in the chart. -/
theorem zero_iff {g : ℝ → ℝ} {a b t : ℝ} (h : Model.IsProfile g a b)
    (ht : t ∈ Model.times) : g t = 0 ↔ t = a ∨ t = b := by
  obtain ⟨_, _, _, _, ha, hb, _, _, neg, pos⟩ := h
  constructor
  · intro hz
    rcases lt_trichotomy t a with l | e | r
    · exact ((pos t ht (.inl l)).ne' hz).elim
    · exact .inl e
    rcases lt_trichotomy t b with l | e | r'
    · exact ((neg t ⟨r, l⟩).ne hz).elim
    · exact .inr e
    · exact ((pos t ht (.inr r')).ne' hz).elim
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

end
end JointTopology.DWhitneyChart
