import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Weierstrass
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Branching
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Cubic

namespace Specs.FourVolumeAnalysis.AN04.D02_02
open D12Complex.TorusSurface
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.WeierstrassEquations (g₂ g₃)

/-- The branching statement applies to every lifted disk atlas, in particular
the one supplied by the projective identification. -/
def weierstrass_cubic : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
    Weierstrass.properties a b ∧
    Branching.properties (lattice a b) (projection a b) (weierstrassP a b) ∧
    Cubic.smooth (g₂ a b) (g₃ a b) ∧
    Cubic.identification a b (g₂ a b) (g₃ a b) (weierstrassP a b) ∧
    ∃ c : ℂ, (c = b ∨ c = -b) ∧ 0 < (c / a).im ∧ lattice a c = lattice a b ∧
      g₂ a c = g₂ a b ∧ g₃ a c = g₃ a b ∧ weierstrassP a c = weierstrassP a b ∧
      ∃ e : Torus a c ≃+ Torus a b,
        (∀ z, e (projection a c z) = projection a b z) ∧
        ∀ q, (q ≠ 0 ∧ (2 : ℕ) • q = 0) ↔ (e q ≠ 0 ∧ (2 : ℕ) • e q = 0)

end Specs.FourVolumeAnalysis.AN04.D02_02
