import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrictSystem

namespace JointAnalysis.AN07.StrictSystem

abbrev chain : StrictSystemSpec.chainType := @StrictChain
noncomputable abbrev topology : StrictSystemSpec.topologyType := @strictLimitTopology
abbrev system : StrictSystemSpec.systemType := @IsStrictSystem

theorem increasing : StrictSystemSpec.Increasing := by
  intro 𝕜 _ E _ _ F _ _ _ _ _ j h
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨i, _, hi⟩ := h.successor n
  exact fun _ ⟨y, hy⟩ => ⟨i y, (LinearMap.congr_fun hi y).trans hy⟩

theorem characterization : StrictSystemSpec.Characterization := by
  intro 𝕜 _ E _ _ F _ _ _ _ _ j t
  exact ⟨fun h => ⟨h.1, h.2.withSeminorms_eq⟩, fun h => ⟨h.1, ⟨h.2⟩⟩⟩

end JointAnalysis.AN07.StrictSystem
