import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Series
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSeries

namespace ShiftLimits.Classical.Series

theorem termwiseDifferentiation : Specs.ShiftLimits.Classical.Series.termwiseDifferentiation :=
  OrdinaryV89.ApSeries.termwiseDifferentiation

theorem logOneAddEstimate : Specs.ShiftLimits.Classical.Series.logOneAddEstimate :=
  OrdinaryV89.ApSeries.logOneAddEstimate

theorem tailProducts : Specs.ShiftLimits.Classical.Series.tailProducts := by
  intro X _ U u hu K hKU hK
  obtain ⟨N, hN⟩ := OrdinaryV89.ApSeries.tailProducts X U u hu K hKU hK
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨hUniform, hPoint⟩ := hN m hm
  refine ⟨hUniform, fun z hz => ?_⟩
  obtain ⟨hSmall, hProd, hNonzero, hError⟩ := hPoint z hz
  have hTail : Summable (fun j => ‖u (j + m) z‖) :=
    (summable_nat_add_iff m).2 (hu.1 z (hKU hz))
  have hLog : Summable (fun j => ‖Complex.log (1 + u (j + m) z)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => Complex.norm_log_one_add_half_le_self (hSmall j))
      (hTail.mul_left (3 / 2 : ℝ))
  exact ⟨hSmall, hLog, hProd, hNonzero, hError⟩

theorem eulerProduct : Specs.ShiftLimits.Classical.Series.eulerProduct := by
  intro f hf hsum
  obtain ⟨hSum, hLocal, hFactors, hProd⟩ := OrdinaryV89.ApSeries.eulerProduct f hf hsum
  exact ⟨f.map_zero, hSum, fun p => ⟨by simpa only [pow_zero] using hf.1, hLocal p⟩,
    hFactors, hProd⟩

end ShiftLimits.Classical.Series
