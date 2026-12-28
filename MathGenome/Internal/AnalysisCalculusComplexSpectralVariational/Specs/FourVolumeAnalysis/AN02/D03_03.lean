import Mathlib.Analysis.Calculus.FDeriv.Basic
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.NormalizedBall

namespace FourVolumeAnalysis.AN02.Expected
open Metric

def derivativeCertificate : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X ≃L[ℝ] Y} {F : X → Y} {a : X} {r q : ℝ} {U : Set X},
    0 < r → IsOpen U → closedBall a r ⊆ U → DifferentiableOn ℝ F U →
    q < 1 → (∀ x ∈ closedBall a r,
      ‖ContinuousLinearMap.id ℝ X - A.symm.toContinuousLinearMap.comp (fderiv ℝ F x)‖ ≤ q) →
    NormalizedOn A F (closedBall a r) q ∧
    (∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r,
      (1 - q) * ‖x - z‖ ≤ normalizedDist A (F x) (F z) ∧
      normalizedDist A (F x) (F z) ≤ (1 + q) * ‖x - z‖) ∧
    {y | normalizedDist A y (F a) ≤ (1 - q) * r} ⊆ F '' closedBall a r ∧
    IsOpen (F '' ball a r) ∧
    {y | normalizedDist A y (F a) < (1 - q) * r} ⊆ F '' ball a r ∧
    ∃ G : Y → X, (∀ S : Set X, S = closedBall a r ∨ S = ball a r →
      Set.MapsTo G (F '' S) S ∧ Set.InvOn G F S (F '' S) ∧
      ∀ y ∈ F '' S, ∀ w ∈ F '' S,
        ‖G y - G w‖ ≤ (1 - q)⁻¹ * normalizedDist A y w) ∧
      ∀ y ∈ F '' ball a r, ∃ e : X ≃L[ℝ] Y,
        e.toContinuousLinearMap = fderiv ℝ F (G y) ∧
        HasFDerivAt G e.symm.toContinuousLinearMap y ∧
        ∀ v : Y, ‖fderiv ℝ G y v‖ ≤ ‖A.symm v‖ / (1 - q)

end FourVolumeAnalysis.AN02.Expected
