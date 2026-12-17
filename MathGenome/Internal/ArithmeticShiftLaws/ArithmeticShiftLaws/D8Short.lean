import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.D8Short
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ProjectedWindows

namespace ArithmeticShiftLaws.D8Short

/-- Short-interval cube norms under projection at the first site
(MD.8, Lemma `short`). -/
theorem short_windows : D8ShortSpec.shortWindowsStatement := by
  intro s hs
  obtain ⟨C, hC, h⟩ :=
    ComplexShiftLimits.Companion.ProjectedWindows.short_windows s hs
  refine ⟨C, hC, ?_⟩
  intro k v e A t m n hm hmn
  exact h e A t ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) v.two_le⟩ m n hm hmn

end ArithmeticShiftLaws.D8Short
