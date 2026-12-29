import MathGenome.Internal.RealAnalysis.D11.Ch06.AbsoluteSeries

open MeasureTheory D11.Ch06.AbsoluteSeries D11.Ch06.ScalarIntegral
open scoped ENNReal
universe u

/-- R057-D11-065. The first omitted index is N, including for the empty sum. -/
def Specs.NotesR057.D11.U065.absoluteSeriesTail : Prop :=
  ∀ {X : Type u} {𝕜 : Type} [MeasurableSpace X] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) (F : ℕ → X → 𝕜),
    (∀ n, Measurable (F n)) →
    (∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ) < ∞ →
    ∀ N : ℕ, scalarIntegrable μ
      (fun x => ‖absoluteSeriesSum F x - ∑ n ∈ Finset.range N, F n x‖) ∧
      (∫⁻ x, ‖absoluteSeriesSum F x - ∑ n ∈ Finset.range N, F n x‖ₑ ∂μ) ≤
        ∑' j, ∫⁻ x, ‖F (N + j) x‖ₑ ∂μ
