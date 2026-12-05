import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.BMOComplete
import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.HardyBMODual
import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.JohnNirenberg
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.BMOAndDuality

namespace AN06.Hardy

/-- BMO completeness, atomic Hardy duality, and John–Nirenberg oscillation bounds. -/
theorem bmo_and_duality : Specs.AN06.Hardy.bmoAndDuality :=
  ⟨bmo_banach, classOf_eq_iff, hardy_bmo_duality, johnNirenberg_moment_bound,
    johnNirenberg_exponential_bound⟩

end AN06.Hardy
