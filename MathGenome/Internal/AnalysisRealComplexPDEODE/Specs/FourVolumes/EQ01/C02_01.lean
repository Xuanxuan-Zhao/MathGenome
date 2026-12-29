import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

open MeasureTheory
namespace FourVolumes.EQ01.C02_01.Spec
open FourVolumes.EQ01.Spatial.Spec

/-- EQ01-C02-01. A real matrix acts as a linear endomorphism of Euclidean space. -/
def classicalTestingType : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n)
    (A : Space n → Space n →L[ℝ] Space n) (u f : Space n → ℝ),
    ContDiffOn ℝ 1 A Ω → ContDiffOn ℝ 2 u Ω → ContinuousOn f Ω →
    ((∀ x ∈ Ω, -P201Specs.divergence (fun y => A y (gradient u y)) x = f x) ↔
      ∀ φ : Test ℝ Ω,
        (∫ x in Ω, inner ℝ (A x (gradient u x)) (gradient φ x)) =
          ∫ x in Ω, f x * φ x)

end FourVolumes.EQ01.C02_01.Spec
