import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopSpencer

open AlgebraicGeometry GeoVolumeTwo GeoVolumeTwo.Analytification
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.Differential
namespace Specs.GeoVolumeTwo.DopHorizontalConnection

def analytifyBundle : Prop :=
  ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom → ∀ (A : LeftModule X), IsFiniteLocallyFree A.M →
    ∃ (O : Functions (An X)) (M : DModule O), Analytifies n A M

end Specs.GeoVolumeTwo.DopHorizontalConnection
