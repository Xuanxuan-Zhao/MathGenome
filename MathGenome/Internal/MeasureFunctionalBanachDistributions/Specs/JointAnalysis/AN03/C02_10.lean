import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.ScalarLp

open MeasureTheory Filter Topology
open scoped ENNReal
universe u
namespace Specs.JointAnalysis.AN03.C02_10

def strictDeviation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {f : ℕ → X → 𝕜} {g : X → 𝕜},
    TendstoInMeasure μ f atTop g ↔
      ∀ δ : ℝ, 0 < δ → Tendsto (fun n => μ {x | δ < ‖f n x - g x‖}) atTop (𝓝 0)

def normToMeasure : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℕ → X → 𝕜} {g : X → 𝕜}
    (hf : ∀ n, MemLp (f n) p μ) (hg : MemLp g p μ),
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) →
      TendstoInMeasure μ f atTop g

def furtherSubsequence : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {f : ℕ → X → 𝕜} {g : X → 𝕜},
    TendstoInMeasure μ f atTop g →
    ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f (s (t n)) x) atTop (𝓝 (g x))

def uniqueLimit : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {f : ℕ → X → 𝕜} {g h : X → 𝕜},
    TendstoInMeasure μ f atTop g → TendstoInMeasure μ f atTop h → g =ᵐ[μ] h

def aeToMeasure : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → 𝕜} {g : X → 𝕜}, (∀ n, Measurable (f n)) →
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → TendstoInMeasure μ f atTop g

def finiteCriterion : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → 𝕜} {g : X → 𝕜}, (∀ n, Measurable (f n)) →
    (TendstoInMeasure μ f atTop g ↔
      ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => f (s (t n)) x) atTop (𝓝 (g x)))

end Specs.JointAnalysis.AN03.C02_10
