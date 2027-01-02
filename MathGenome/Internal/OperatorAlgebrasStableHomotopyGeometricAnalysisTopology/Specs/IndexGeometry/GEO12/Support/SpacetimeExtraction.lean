import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A04

open Filter Set IndexGeometry.GEO12
open IndexGeometry.GEO12.ReferenceSlice IndexGeometry.GEO12.Pointed
open IndexGeometry.GEO12.FixedAtlas IndexGeometry.GEO12.RicciFlow

namespace Specs.IndexGeometry.GEO12.Support.SpacetimeExtraction

def result : Prop :=
  ∀ {A : ℕ → Manifold} {M : Manifold} {p : M} {q : ∀ i, A i}
      {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {B : ∀ i, RiemannianMetric (A i)}
      {b : RiemannianMetric M} {E : Comparison p q}
      {a : ℝ} {I : Set ℝ} {J : ℕ → Set ℝ} {F : ∀ i, ℝ → RiemannianMetric (A i)},
      0 < ρ → ReferenceData n ρ K B → ReferenceLimit n E B b → FlowData B a I J F →
      (∀ D : Set ℝ, IsCompact D → D ⊆ I → ∀ᶠ i in atTop, D ⊆ J i) →
      (∀ L : Set ℝ, IsCompact L → Convex ℝ L → a ∈ L → L ⊆ I →
        ∃ (R : ℝ) (W : ℕ → ℕ → ℝ), 1 ≤ R ∧ ∀ᶠ i in atTop,
          (∀ t ∈ L, Comparable (B i) (F i t) R) ∧
          ∀ k, TimeBounds (B i) L (fun t => jet (B i) (metricForm (F i t)) k) (W k)) →
      ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (H : ℝ → RiemannianMetric M),
        flowAlong (restrict E ψ hψ) (fun i => J (ψ i)) (fun i => F (ψ i)) I H

end Specs.IndexGeometry.GEO12.Support.SpacetimeExtraction
