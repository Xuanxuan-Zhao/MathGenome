import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.TorusCover
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.EllipticCounts

open D12Complex D12Complex.TorusSurface

namespace Specs.FourVolumeAnalysis.AN04.D02_01

def entire_constant : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
    ∀ f : ℂ → ℂ, HolomorphicOn Set.univ f → Periodic a b f →
      ∃ c : ℂ, ∀ z : ℂ, f z = c

/-- AN04-D02-01. The surface includes connectedness, and the sheets and
descent assertions identify the local coordinates used for class counts. -/
def complex_tori_residues_divisors : Prop :=
  TorusCover.surface_cover ∧ TorusCover.sheets ∧ TorusCover.correspondence ∧
  entire_constant ∧ EllipticCounts.residues ∧ EllipticCounts.counts ∧
  EllipticCounts.sum_constraint

end Specs.FourVolumeAnalysis.AN04.D02_01
