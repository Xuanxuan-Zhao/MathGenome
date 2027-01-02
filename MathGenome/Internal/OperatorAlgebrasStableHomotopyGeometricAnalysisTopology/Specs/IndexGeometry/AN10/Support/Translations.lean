import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Haar

noncomputable section
namespace IndexGeometry.AN10.Translations.Spec
open MeasureTheory Haar.Spec
open scoped ENNReal Topology
universe u

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

def leftOrbits : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ),
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    (∀ t, Isometry (leftTranslation μ hμ p t)) ∧
    ∀ f : ScalarLp μ p, Continuous (fun t => leftTranslation μ hμ p t f)

def rightOrbits : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ),
    (∀ t, Isometry (rightTranslation μ hμ t)) ∧
    ∀ f : ScalarLp μ 1, Continuous (fun t => rightTranslation μ hμ t f)

def cutoffs : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ),
    ∃ u : OrderDual {V : Set G // V ∈ 𝓝 (1 : G)} → Cc G,
      ∀ V, tsupport (u V) ⊆ (OrderDual.ofDual V).val ∧
        (∀ x, ∃ r : ℝ, 0 ≤ r ∧ u V x = (r : ℂ)) ∧ (∫ x, u V x ∂μ) = 1

end IndexGeometry.AN10.Translations.Spec
