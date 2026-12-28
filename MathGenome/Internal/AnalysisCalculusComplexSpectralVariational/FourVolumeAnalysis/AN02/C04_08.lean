import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_08
import MathGenome.Internal.MultivariableAnalysis.D04.C07.RegionSubstitution

namespace FourVolumeAnalysis.AN02.Integration

theorem riemannSubstitution : Specs.FourVolumeAnalysis.AN02.Integration.riemannSubstitution := by
  intro n _ U V e φ ψ hU hV hφ hψ he hi f hb hk
  obtain ⟨hbg, hkg, _, _, hiff, heq⟩ :=
    D04.RiemannSubstitution.riemann_substitution e φ ψ hU hV hφ hψ he hi f hb hk
  exact ⟨hbg, hkg, hiff, heq⟩

theorem jordanSubstitution : Specs.FourVolumeAnalysis.AN02.Integration.jordanSubstitution := by
  intro n _ U V p hp S hS hK hU
  obtain ⟨rfl, rfl, hf, hi⟩ := hp
  obtain ⟨hb, hj⟩ := D04.RegionSubstitution.jordan_image p hf hi S hS hK hU
  exact ⟨hb, hj, D04.RegionSubstitution.region_substitution p hf hi S hS hK hU,
    D04.RegionSubstitution.volume_substitution p hf hi S hS hK hU⟩

end FourVolumeAnalysis.AN02.Integration
