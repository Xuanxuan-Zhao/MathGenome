import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A04

open IndexGeometry.GEO12 IndexGeometry.GEO12.ReferenceSlice
open IndexGeometry.GEO12.Pointed IndexGeometry.GEO12.FixedAtlas
open IndexGeometry.GEO12.RicciFlow Filter Set

def Specs.IndexGeometry.GEO12.ricciLimitEquation : Prop :=
  ∀ {A : ℕ → Manifold} {M : Manifold} {p : M} {q : ∀ i, A i}
      {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {B : ∀ i, RiemannianMetric (A i)}
      {b : RiemannianMetric M} {E : Comparison p q}
      {a : ℝ} {I : Set ℝ} {J : ℕ → Set ℝ} {F : ∀ i, ℝ → RiemannianMetric (A i)}
      {H : ℝ → RiemannianMetric M},
      0 < ρ → ReferenceData n ρ K B → ReferenceLimit n E B b → FlowData B a I J F →
      flowAlong E J F I H → IsFlow H I
