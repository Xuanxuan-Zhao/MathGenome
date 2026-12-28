import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D02_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Weierstrass
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Branching
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Cubic

namespace FourVolumeAnalysis.AN04.D02_02
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.WeierstrassEquations (g₂ g₃)

theorem weierstrass_cubic : Specs.FourVolumeAnalysis.AN04.D02_02.weierstrass_cubic := by
  intro a b hab
  obtain ⟨hs, hi⟩ := Cubic.projective_cubic a b hab
  obtain ⟨c, hc, _, hpos, hL⟩ := PositivePeriods.orient a b hab
  obtain ⟨e, he, _, _⟩ := PositivePeriods.class_equiv a b c hL
  refine ⟨Weierstrass.elliptic_series a b hab, Branching.branching a b hab,
    hs, hi, c, hc, hpos, hL, ?_, ?_, ?_, e, he, ?_⟩
  · unfold g₂
    exact congrArg (60 * ·) (PositivePeriods.lattice_sums a b c hL (fun z => 1 / z ^ 4)).2
  · unfold g₃
    exact congrArg (140 * ·) (PositivePeriods.lattice_sums a b c hL (fun z => 1 / z ^ 6)).2
  · funext z
    exact (PositivePeriods.lattice_sums a b c hL (fun l => 1 / (z - l) ^ 2 - 1 / l ^ 2)).1
  · intro q
    rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff, Ne, Ne, EmbeddingLike.map_eq_zero_iff]

end FourVolumeAnalysis.AN04.D02_02
