import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A04

open IndexGeometry.GEO12 IndexGeometry.GEO12.ReferenceSlice
open IndexGeometry.GEO12.Pointed IndexGeometry.GEO12.FixedAtlas
open IndexGeometry.GEO12.RicciFlow Filter Set

def Specs.IndexGeometry.GEO12.nativeReferenceLimit : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 0 < ρ → ∀ (K : ℕ → ℝ) (A : ℕ → Manifold)
      (q : ∀ i, A i) (B : ∀ i, RiemannianMetric (A i)), ReferenceData n ρ K B →
      ∃ (φ : ℕ → ℕ) (M : Manifold) (p : M) (b : RiemannianMetric M)
        (E : Comparison (A := fun i => A (φ i)) p (fun i => q (φ i))),
        StrictMono φ ∧ ReferenceLimit n E (fun i => B (φ i)) b
