import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GH
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Relations

open GromovHausdorff

universe u v

namespace Specs.Geo05

/-- Some correspondence has distortion at most twice the Gromov–Hausdorff distance. -/
def ExistsCorrespondenceDistortionLe : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    ∃ R : Set (X × Y), Relations.isCorrespondenceValue R ∧
      Relations.relationDistortionRealValue R ≤ 2 * ghDist X Y

/-- Half the distortion of any correspondence bounds the Gromov–Hausdorff distance. -/
def GHDistLeHalfDistortion : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {R : Set (X × Y)},
    Relations.isCorrespondenceValue R → ghDist X Y ≤ Relations.relationDistortionRealValue R / 2

/-- The Gromov–Hausdorff distance is half the infimum of correspondence distortions. -/
def GHDistEqHalfInfDistortion : Prop :=
  ∀ (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    ghDist X Y = (sInf {d : ℝ | ∃ R : Set (X × Y),
      Relations.isCorrespondenceValue R ∧ Relations.relationDistortionRealValue R = d}) / 2

end Specs.Geo05
