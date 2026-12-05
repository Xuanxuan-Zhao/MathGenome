import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PlancherelAndInversion
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PlancherelSurjective
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.AbsoluteInversion

namespace FourierAN06.LCA

universe u

/-- Plancherel and Fourier inversion for every locally compact abelian group. -/
theorem plancherelAndInversion : Specs.FourierAN06.LCA.plancherelAndInversionProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m hm
  exact ⟨existsUnique_plancherelEquiv μ m hm, absoluteInversion μ m hm⟩

end FourierAN06.LCA
