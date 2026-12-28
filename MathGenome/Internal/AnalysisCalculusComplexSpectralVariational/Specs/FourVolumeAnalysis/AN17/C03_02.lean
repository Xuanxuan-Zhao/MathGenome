import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

open Topology
universe u v
namespace FourVolumeAnalysis.AN17.Specs

/-- AN17-C03-02, with local regularity for sensitivity. The real number
`p` represents the finite infimum at zero, without an attainment hypothesis. -/
def local_value_support : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Φ : X × Y → WithTop ℝ), Proper Φ → IsConvex Φ →
    ∀ (p r M : ℝ), marginal Φ 0 = (p : EReal) → 0 < r →
    (∀ y : Y, ‖y‖ < r → marginal Φ y ≤ (M : EReal)) →
    (∀ y, marginal Φ y ≠ ⊥) ∧
    (∃ U : Set Y, U ∈ 𝓝 (0 : Y) ∧ ∃ K : NNReal,
      (∀ y ∈ U, marginal Φ y = ((marginal Φ y).toReal : EReal)) ∧
      LipschitzOnWith K (fun y => (marginal Φ y).toReal) U) ∧
    (∃ q : Y →L[ℝ] ℝ, ∀ y, ((p + q y : ℝ) : EReal) ≤ marginal Φ y)

end FourVolumeAnalysis.AN17.Specs
