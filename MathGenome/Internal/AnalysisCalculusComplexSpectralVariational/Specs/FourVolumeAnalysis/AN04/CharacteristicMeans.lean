import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CountingBridge
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.MeanComparison

open Set Metric D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected

def characteristicMeans : Prop :=
  ∀ F : Map, NonconstantMap F → ∀ R : ℝ, 1 < R →
    ∃ (U : Set ℂ) (P : ℂ → ℂ) (Q : Polynomial ℂ),
      closedBall 0 R ⊆ U ∧ AnalyticOnNhd ℂ P U ∧
      (∀ z ∈ U, meromorphicOrderAt Q.eval z = (multiplicity F sphereInfty z : ℕ) ∧
        (Q.eval z ≠ 0 → P z = Q.eval z * scalarFinitePart F z) ∧
        (Q.eval z = 0 → P z ≠ 0)) ∧
      CircleSubmeanOn U (fun z => Real.log (max ‖P z‖ ‖Q.eval z‖)) ∧
      ∀ r ∈ Icc 1 R, characteristic F r =
        Real.circleAverage (fun z => Real.log (max ‖P z‖ ‖Q.eval z‖)) 0 r -
          Real.log ‖meromorphicTrailingCoeffAt Q.eval 0‖

def characteristicRegularity : Prop :=
  ∀ F : Map, NonconstantMap F →
    ContinuousOn (characteristic F) (Ici 1) ∧ MonotoneOn (characteristic F) (Ici 1)

end FourVolumeAnalysis.Nevanlinna.Expected
