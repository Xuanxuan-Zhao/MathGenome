import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.AtomicData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.BMOData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.HardyBMODual
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Hardy.HardyBMODuality

/-! Complex Hardy–BMO duality for the atomic Hardy space of AN-06. -/

namespace AN06.Hardy

open ExpandedFA.Hardy (bmo_class_eq_iff)

/-- The continuous functional agrees with integration against the representative
on each finite atom sum. -/
abbrev Represents := @Specs.AN06.Hardy.Represents

/-- The integral pairing realizes BMO modulo a.e. constants as the continuous
complex dual of atomic H¹, with equivalent norms. -/
theorem hardy_bmo_duality : Specs.AN06.Hardy.hardyBMODualityType := by
  have hdual := ExpandedFA.Hardy.HardyBMODuality.hardy_bmo_duality
  intro d _hd
  obtain ⟨C, hC, specialize⟩ := hdual.2 d
  obtain ⟨hsurj, hbounds⟩ := specialize ℂ
  refine ⟨C, hC, ?_, hsurj, ?_⟩
  · intro b
    obtain ⟨Λ, hΛ, _, huniq⟩ := hdual.1 d ℂ b
    exact ⟨Λ, hΛ, huniq⟩
  · intro b Λ hΛ
    obtain ⟨hupper, hlower, hclass⟩ := hbounds b Λ hΛ
    exact ⟨hupper, hlower, fun b' => (hclass b').trans (bmo_class_eq_iff b' b).symm⟩

end AN06.Hardy
