import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopHorizontal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPoint

namespace Specs.GeoVolumeTwo.DOP03
open AlgebraicGeometry CategoryTheory _root_.GeoVolumeTwo
open GeoVolumeTwo.Differential GeoVolumeTwo.Analytification GeoVolumeTwo.AnalyticD
open GeoVolumeTwo.Spencer GeoVolumeTwo.HorizontalComparison

/-- Proposition 17.3. The ordinary Spencer Hom complex starts in degree zero.
ComparisonAt identifies its normalized derived object and the reversed Hom
with the shifted horizontal sheaf and its shifted dual. -/
def spencerAndLocalComparison : Prop :=
  AlgResolution ∧ AlgForward ∧ AlgBackward ∧ AlgMaps ∧
  AnRealization ∧ ComputeDR ∧ Naturality ∧
  ∀ (X : Space) (n : ℕ) (hs : SmoothVariety X), SmoothOfRelativeDimension n X.hom →
    letI : Fact (good X) := ⟨hs.2.2.1, hs.2.2.2, hs.2.1⟩
    (∀ A : LeftModule X, IsFiniteLocallyFree A.M →
      (∃ (O : Functions (An X)) (M : DModule O), Analytifies n A M) ∧
      ∀ (O : Functions (An X)) (M : DModule O), Analytifies n A M →
        Bundle M.toOModule ∧ ComparisonAt n M) ∧
    ∀ p : Points X,
      (∃ A : LeftModule X, DopPoint.IsDelta p A) ∧
      ∀ A : LeftModule X, DopPoint.IsDelta p A →
        (∃ (O : Functions (An X)) (M : DModule O), Analytifies n A M) ∧
        ∀ (O : Functions (An X)) (M : DModule O), Analytifies n A M →
          ∀ P : D (An X),
            (DR n M P ↔ Nonempty (DopPoint.sky (T := An X) p ≅ P)) ∧
            (Sol n M P ↔ Nonempty (DopPoint.sky (T := An X) p ≅ P))

end Specs.GeoVolumeTwo.DOP03
