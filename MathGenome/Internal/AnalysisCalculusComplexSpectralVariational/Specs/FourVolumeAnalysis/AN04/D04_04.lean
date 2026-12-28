import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.ExpCover
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.TorusCover
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C04_03

open D12Complex D12Complex.Surfaces D12Complex.Ch20.ModelCoverings
open D12Complex.TorusSurface FourVolumeAnalysis.AN04 Set

namespace Specs.FourVolumeAnalysis.AN04.ExplicitCovers

/-- Equality of the deck action with the indicated family of translations. -/
def translations {X Y : Type} [TopologicalSpace X] (S : RiemannSurface X)
    (p : X → Y) (coord : X → ℂ) (L : Set ℂ) : Prop :=
  (∀ g ∈ deckGroup S p, ∃ l ∈ L, ∀ x, coord (g x) = coord x + l) ∧
  (∀ l ∈ L, ∃ g ∈ deckGroup S p, ∀ x, coord (g x) = coord x + l)

def periods : Set ℂ := range fun k : ℤ => (k : ℂ) * period

def puncturedPlane : Prop :=
  UniversalCovering plane (planeDomain {z : ℂ | z ≠ 0} puncturedPlane_domain) expProjection ∧
  translations plane expProjection id periods

def diskModel (U V : Set ℂ) : Prop :=
  Complex.exp ⁻¹' V = U ∧
  (∃ F, IsBiholomorphism U (Metric.ball 0 1) F) ∧
  ∃ (hU : IsDomain U) (hV : IsDomain V) (p : U → V),
    (∀ x, (p x).val = Complex.exp x.val) ∧
    UniversalCovering (planeDomain U hU) (planeDomain V hV) p ∧
    translations (planeDomain U hU) p Subtype.val periods

def puncturedDisk : Prop :=
  diskModel {w | w.re < 0} {z | ‖z‖ < 1 ∧ z ≠ 0}

def annulus : Prop :=
  ∀ r R : ℝ, 0 < r → r < R →
    diskModel {w | Real.log r < w.re ∧ w.re < Real.log R} {z | r < ‖z‖ ∧ ‖z‖ < R}

def torus : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
    (∃ d : ℝ, Separation a b d ∧ ∃ S : RiemannSurface (Torus a b),
      S.atlas = quotientAtlas a b d ∧ UniversalCovering plane S (projection a b)) ∧
    translations plane (projection a b) id (lattice a b : Set ℂ)

end Specs.FourVolumeAnalysis.AN04.ExplicitCovers
