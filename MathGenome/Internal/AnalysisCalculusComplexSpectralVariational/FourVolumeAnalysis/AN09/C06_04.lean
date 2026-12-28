import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.HilleYosida

open ExpandedFA.Semigroups ExpandedFA.Unbounded.OperatorDomainsSpec

namespace FourVolumeAnalysis.AN09

theorem hilleYosida : GenerationSpec.characterization := by
  intro 𝕜 X _ _ _ _ A M ω hM hd hc
  have h := HilleYosida.characterization A M ω hM hd hc
  constructor
  · rintro ⟨T, hg, hb⟩
    exact h.mp ⟨T, hg, hM, hb⟩
  · intro hr
    obtain ⟨T, hg, _, hb⟩ := h.mpr hr
    exact ⟨T, hg, hb⟩

theorem yosidaApproximation : GenerationSpec.approximation := by
  intro 𝕜 X _ _ _ _ A M T hM hd hc hg hb x b hb0
  have bound : C0SemigroupSpec.exponentialBoundValue T M 0 :=
    ⟨hM, fun t => by simpa only [zero_mul, Real.exp_zero, mul_one] using hb t⟩
  simpa only [YosidaConstructionSpec.exponential, YosidaConstructionSpec.approximant,
    YosidaConstructionSpec.scaledResolvent, smul_sub, smul_smul, pow_two,
    YosidaConstructionSpec.positiveResolvent] using
    HilleYosida.zero_shift_approximation A M T hd hc hg bound x b hb0

theorem powerBoundOfFirst : GenerationSpec.firstBound := by
  intro 𝕜 X _ _ _ R M ω r h n
  rw [← div_pow]
  exact (norm_pow_le' R n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg R) h _)

theorem contractionResolventPowers : GenerationSpec.contractionBound := by
  intro 𝕜 X _ _ _ A ω r _ h n
  simpa only [one_pow] using
    powerBoundOfFirst (resolventValue (algebraMap ℝ 𝕜 r) A) 1 ω r h n

end FourVolumeAnalysis.AN09
