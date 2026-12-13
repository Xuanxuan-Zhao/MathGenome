import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DOP03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopSpencer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopHorizontal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopPoint

namespace GeoVolumeTwo.DOP03
open Analytification Spencer HorizontalComparison

theorem spencerAndLocalComparison : Specs.GeoVolumeTwo.DOP03.spencerAndLocalComparison := by
  refine ⟨algResolution, algForward, algBackward, algMaps, anRealization, computeDR,
    naturality, ?_⟩
  intro X n hs hn
  letI : Fact (good X) := ⟨hs.2.2.1, hs.2.2.2, hs.2.1⟩
  refine ⟨algebraicComparison X n hs hn, ?_⟩
  intro p
  obtain ⟨existsDelta, compare⟩ := DopPoint.comparison X n hs hn p
  refine ⟨existsDelta, ?_⟩
  intro A hA
  obtain ⟨existsAnalytic, normalized⟩ := compare A hA
  exact ⟨existsAnalytic, fun O M hM => (normalized O M hM).2⟩

end GeoVolumeTwo.DOP03
