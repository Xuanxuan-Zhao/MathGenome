import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.VolumeLower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciBounds

noncomputable section
open Filter Set
namespace Specs.IndexGeometry.GEO12.PointedFlows
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.RicciFlow
open _root_.IndexGeometry.GEO12.VolumeLower _root_.IndexGeometry.GEO12.Pointed
open _root_.IndexGeometry.GEO12.ReferenceSlice _root_.IndexGeometry.GEO12.FixedAtlas

/-- Use boundaryless charts as in the reference-slice compactness theorem.
B controls the reference slice. The longer slabs may have different bounds.
I can be Iio 0 or Icc (-1) 0, with reference time -1 in either case. -/
def compactness : Prop :=
  ∀ (n : ℕ) (B : ℝ), ∃ r₀ : ℝ, 0 < r₀ ∧
  ∀ (r L : ℝ), 0 < r → r ≤ r₀ →
  ∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧
  ∀ (M : ℕ → Manifold) (p : ∀ i, M i) (J : ℕ → Set ℝ)
    (g : ∀ i, ℝ → RiemannianMetric (M i)) (a : ℝ) (I : Set ℝ)
    (V : ∀ i, Volume (g i a)),
    Convex ℝ I → a ∈ I →
    (∀ i, (M i).dim = n ∧ (M i).kind = .euclidean ∧ Closed (M i) ∧ ConnectedSpace (M i)) →
    (∀ᶠ i in atTop, (∀ x, rmNorm (g i a) x ≤ B) ∧ L ≤ mu (g i a) (V i) (r^2)) →
    (∀ D : Set ℝ, IsCompact D → Convex ℝ D → a ∈ D → D ⊆ I →
      ∃ s δ K : ℝ, 0 < δ ∧ (∀ t ∈ D, s + δ ≤ t) ∧
        ∀ᶠ i in atTop, ∃ U : Set ℝ, Convex ℝ U ∧ s ∈ U ∧ D ⊆ U ∧ U ⊆ J i ∧
          IsFlow (g i) U ∧ ∀ t ∈ U, ∀ x, rmNorm (g i t) x ≤ K) →
    (∀ᶠ i in atTop, (∀ x, κ ≤ ballVol (V i) x r / r^n) ∧ Injectivity (g i a) ρ) ∧
    FlowData (A := M) (fun i => g i a) a I J g ∧
    ∃ (φ : ℕ → ℕ) (N : Manifold) (q : N) (h : ℝ → RiemannianMetric N),
      StrictMono φ ∧ N.dim = n ∧ N.kind = .euclidean ∧ ConnectedSpace N ∧ IsFlow h I ∧
      completePointedFlowConvergence (A := fun i => M (φ i)) (fun i => p (φ i))
        (fun i => J (φ i)) (fun i => g (φ i)) q I h

/-- An isometric copy in a boundaryless atlas on which the exponential
radius test of D04.A04 is defined. -/
def compatibleRadius {M : Manifold} (g : RiemannianMetric M) (ρ : ℝ) : Prop :=
  ∃ (N : Manifold) (f : N ≃ M) (b : RiemannianMetric N),
    N.dim = M.dim ∧ N.kind = .euclidean ∧ Smooth N M f ∧ Smooth M N f.symm ∧
    (∀ x v w, b.g x v w = g.g (f x) (mfderiv N.model M.model f x v)
      (mfderiv N.model M.model f x w)) ∧ Injectivity b ρ

/-- The closed case with no restriction on the input chart models. -/
def closedCompactness : Prop :=
  ∀ (n : ℕ) (B : ℝ), ∃ r₀ : ℝ, 0 < r₀ ∧
  ∀ (r L : ℝ), 0 < r → r ≤ r₀ →
  ∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧
  ∀ (M : ℕ → Manifold) (p : ∀ i, M i) (J : ℕ → Set ℝ)
    (g : ∀ i, ℝ → RiemannianMetric (M i)) (a : ℝ) (I : Set ℝ)
    (V : ∀ i, Volume (g i a)),
    Convex ℝ I → a ∈ I →
    (∀ i, (M i).dim = n ∧ Closed (M i) ∧ ConnectedSpace (M i)) →
    (∀ᶠ i in atTop, (∀ x, rmNorm (g i a) x ≤ B) ∧ L ≤ mu (g i a) (V i) (r^2)) →
    (∀ D : Set ℝ, IsCompact D → Convex ℝ D → a ∈ D → D ⊆ I →
      ∃ s δ K : ℝ, 0 < δ ∧ (∀ t ∈ D, s + δ ≤ t) ∧
        ∀ᶠ i in atTop, ∃ U : Set ℝ, Convex ℝ U ∧ s ∈ U ∧ D ⊆ U ∧ U ⊆ J i ∧
          IsFlow (g i) U ∧ ∀ t ∈ U, ∀ x, rmNorm (g i t) x ≤ K) →
    (∀ᶠ i in atTop, (∀ x, κ ≤ ballVol (V i) x r / r^n) ∧ compatibleRadius (g i a) ρ) ∧
    FlowData (A := M) (fun i => g i a) a I J g ∧
    ∃ (φ : ℕ → ℕ) (N : Manifold) (q : N) (h : ℝ → RiemannianMetric N),
      StrictMono φ ∧ N.dim = n ∧ N.kind = .euclidean ∧ ConnectedSpace N ∧ IsFlow h I ∧
      completePointedFlowConvergence (A := fun i => M (φ i)) (fun i => p (φ i))
        (fun i => J (φ i)) (fun i => g (φ i)) q I h
end Specs.IndexGeometry.GEO12.PointedFlows
