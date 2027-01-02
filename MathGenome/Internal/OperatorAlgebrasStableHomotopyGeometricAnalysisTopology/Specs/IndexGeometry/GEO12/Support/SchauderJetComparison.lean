import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SchauderJets
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSchauder

open Set
namespace IndexGeometry.GEO12.Localization.Higher
open Sobolev Parabolic.Systems Flat

def expected_controlled_to_jets : Prop :=
  ∀ (M : Manifold) (K : Type) [RCLike K] (k : ℕ) (α T₀ : ℝ),
    0 < α → α < 1 → 0 < T₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X M) (R a b B : ℝ), a < b → b - a ≤ T₀ → 0 ≤ B →
      ∀ v : Fn M K, controlled (M := M) (Metric.ball x R) (Icc a b) k α B v →
        Jets M (Metric.ball x R) (Icc a b) k α (C * B) v

def expected_jets_to_controlled : Prop :=
  ∀ (M : Manifold) (K : Type) [RCLike K] (k : ℕ) (α T₀ : ℝ),
    0 < α → α < 1 → 0 < T₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X M) (R a b B : ℝ), a < b → b - a ≤ T₀ → 0 ≤ B →
      ∀ v : Fn M K, Jets M (Metric.ball x R) (Icc a b) k α B v →
        controlled (M := M) (Metric.ball x R) (Icc a b) k α (C * B) v

end IndexGeometry.GEO12.Localization.Higher
