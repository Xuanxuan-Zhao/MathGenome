import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.MomentInverse
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RestoreRoots
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.SelectPower
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.MixedIid
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.OrdinaryStructure

open Filter

namespace ShiftLimits

/-- Power selection and noise-law extraction preserve the prescribed process limit. -/
theorem ordinaryStructure : OrdinaryStructureSpec.statement := by
  rintro f X ⟨N, hX⟩
  obtain ⟨data, hcutoffs⟩ := exists_powerData f N hX.1
  have hselected : IsShiftLimitAlong (fun _ => f.circleExtend) (selectedCutoffs data) X := by
    refine ⟨hcutoffs, ?_⟩
    cases data with
    | noPower _ => exact hX.2
    | positive d => exact hX.2.comp d.approximation.strictMono_subsequence.tendsto_atTop
  obtain ⟨ν, s, hs, hν⟩ := SeqCompactSpace.tendsto_subseq (powerNoiseLaw data)
  have hsub : IsShiftLimitAlong (fun _ => f.circleExtend) (selectedCutoffs data ∘ s) X :=
    ⟨hcutoffs.comp hs.tendsto_atTop, hselected.2.comp hs.tendsto_atTop⟩
  obtain ⟨⟨Y, hY⟩, _⟩ :=
    restoreRoots moment_inverse Mixing.MixedIid.iidShiftLimit data s X ν hX.1 hs hsub hν
  exact ⟨Y, ν, hY⟩

end ShiftLimits
