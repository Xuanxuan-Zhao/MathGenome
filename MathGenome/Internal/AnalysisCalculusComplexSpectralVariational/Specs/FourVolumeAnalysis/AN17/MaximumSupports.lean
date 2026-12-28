import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MaximumExpansion
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_06

namespace FourVolumeAnalysis.AN17
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)
universe v

def maximumSupportsStatement : Prop :=
  ∀ {n : ℕ} {ι : Type v} [Finite ι] [Nonempty ι] {U : Set (V n)}
    {f : ι → V n → ℝ} (hU : IsOpen U), (∀ i, ContDiffOn ℝ 1 (f i) U) →
    ∃ hL : LocallyLipschitzOn U (familyMax f), ∀ x : V n, ∀ hx : x ∈ U,
      let H := convexHull ℝ (Set.range (fun i : {i // f i x = familyMax f x} =>
        gradient (f i.val) x))
      regularSubdiff U hU (fun y => (familyMax f y : EReal)) x = H ∧
      limitingSubdiff U hU (fun y => (familyMax f y : EReal)) x = H ∧
      clarkeSubdiff U hU (familyMax f) hL x hx = H

end FourVolumeAnalysis.AN17
