import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.ScalarLp

open MeasureTheory Filter Topology
open scoped ENNReal
universe u
namespace Specs.JointAnalysis.AN03.C02_11

/-- The tail test for a sequence of integrable functions. -/
def tail {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    (μ : Measure X) (f : ℕ → X → 𝕜) : Prop :=
  Tendsto (fun R : ℝ => ⨆ n, ∫⁻ x in {x | R < ‖f n x‖}, ‖f n x‖ₑ ∂μ) atTop (𝓝 0)

def characterization : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → 𝕜}, (∀ n, Measurable (f n)) → (∀ n, MemLp (f n) 1 μ) →
    (tail μ f ↔ (⨆ n, eLpNorm (f n) 1 μ) < ∞ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ A : Set X,
        MeasurableSet A → μ A ≤ δ → (⨆ n, ∫⁻ x in A, ‖f n x‖ₑ ∂μ) ≤ ε)

def vitali : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → 𝕜} {g : X → 𝕜}, (∀ n, Measurable (f n)) →
    ∀ hf : ∀ n, MemLp (f n) 1 μ, Measurable g →
      ((∃ hg : MemLp g 1 μ, Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) ↔
        TendstoInMeasure μ f atTop g ∧ tail μ f)

end Specs.JointAnalysis.AN03.C02_11
