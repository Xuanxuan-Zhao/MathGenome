import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.FredholmPole
import Mathlib.Analysis.Meromorphic.Basic

namespace FourVolumeAnalysis.AN09.C02_07.Spec

/-- Preconnectedness allows the empty domain. At every singular point
`Pole` includes punctured invertibility, nonremovability and the Laurent
expansion with finite-rank negative coefficients. -/
def alternative : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Ω : Set ℂ), IsOpen Ω → IsPreconnected Ω →
    ∀ K : ℂ → X →L[ℂ] X, DifferentiableOn ℂ K Ω →
    (∀ z ∈ Ω, IsCompactOperator (K z)) →
    let F := fun z => 1 - K z
    let G := fun z => Ring.inverse (F z)
    let U := {z ∈ Ω | IsUnit (F z)}
    (∀ z ∈ Ω, ¬ IsUnit (F z)) ∨
      (IsOpen U ∧ AnalyticOnNhd ℂ G U ∧ MeromorphicOn G Ω ∧
        ∀ a ∈ Ω, ¬ IsUnit (F a) → FredholmPole.Pole F a)

end FourVolumeAnalysis.AN09.C02_07.Spec
