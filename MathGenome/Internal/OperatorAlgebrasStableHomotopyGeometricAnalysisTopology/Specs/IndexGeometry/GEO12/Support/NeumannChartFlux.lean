import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannCharts
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.SharpTraceBound

noncomputable section
open Set MeasureTheory ExpandedFA.Sobolev ExpandedFA.Sobolev.Trace
open ExpandedFA.Sobolev.HalfSpace ExpandedFA.Sobolev.Lines
open ExpandedFA.PartIV.SecondTraceFlat ExpandedFA.PartIV.SharpTraceBound
open scoped ENNReal

namespace IndexGeometry.GEO12.Neumann.Localization

def ChartFlux : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 →
  ∀ (δ B : ℝ), 0 < δ → 1 ≤ B → ∀ χ : X → ℝ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (g : Cometric) (U : Set X) (Φ : OpenPartialHomeomorph X X),
    Patch true g δ B χ U Φ →
    (∀ x ∈ Φ.source ∩ frontier (ball : Set X), ∀ i j, g i j x = g j i x) →
  ∀ (z : S ball 2 2) (u : S (Ω true) 2 2), Localized true χ Φ z u →
  ∀ (R : ℝ), 0 ≤ R → ∀ V : I → S ball 1 p, (∀ i, ‖V i‖ ≤ R) →
  ∀ (T₂ : S ball 1 2 →L[ℝ] Lp ℝ 2 σ) (Tₚ : S ball 1 p →L[ℝ] Lp ℝ p σ),
    IsTrace T₂ → IsTrace Tₚ →
    (∀ᵐ x ∂σ, (∑ i, x i * ∑ j, density g x * g i j x * T₂ (derivativePart j z) x) =
      ∑ i, x i * Tₚ (V i) x) →
  ∀ (S₂ : S (Ω true) 1 2 →L[ℝ] Lp ℝ 2 (volume : Measure (Transverse n)))
    (Sₚ : S (Ω true) 1 p →L[ℝ] Lp ℝ p (volume : Measure (Transverse n))),
    CoordinateTraceCondition n S₂ → CoordinateTraceCondition n Sₚ →
    ∃ G : S (Ω true) 1 p, ‖G‖ ≤ C * R ∧
      reindexedTrace n S₂ (derivativePart n u) =ᵐ[volume] reindexedTrace n Sₚ G

end IndexGeometry.GEO12.Neumann.Localization
