import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.ScalarLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped ENNReal
universe u
namespace Specs.JointAnalysis.AN03.C06_01

/-- Completeness for the canonical scalar normed space, with its scalar norm law. -/
def banach : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (𝕜 : Type) [RCLike 𝕜]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    CompleteSpace (Lp 𝕜 p μ) ∧
    ∀ (c : 𝕜) (f : Lp 𝕜 p μ), ‖c • f‖ = ‖c‖ * ‖f‖

def holder : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (f : Lp 𝕜 p μ) (g : Lp 𝕜 q μ),
    Integrable (fun x => f x * g x) μ ∧
    (∫ x, ‖f x * g x‖ ∂μ) ≤ ‖f‖ * ‖g‖

def minkowski : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f h : Lp 𝕜 p μ),
    ‖f + h‖ ≤ ‖f‖ + ‖h‖

end Specs.JointAnalysis.AN03.C06_01
