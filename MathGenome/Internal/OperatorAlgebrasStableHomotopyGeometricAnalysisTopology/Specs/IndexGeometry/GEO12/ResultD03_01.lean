import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Extrinsic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanValue

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory Metric
namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry Extrinsic

abbrev Plane := Ambient 2
variable {N : Manifold} (h : RiemannianMetric N) (u : Plane → N)

def partialMap (i : Fin 2) (x : Plane) : Tangent N (u x) :=
  mfderiv 𝓘(ℝ, Plane) N.model u x (EuclideanSpace.single i 1)

def density (x : Plane) : ℝ :=
  (∑ i, h.g (u x) (partialMap u i x) (partialMap u i x)) / 2

/-- Trace of the pullback derivative in the constant Cartesian frame. -/
def tension (x : Plane) : Tangent N (u x) :=
  let a := u x
  ∑ i : Fin 2,
    ((mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) a).inverse
      (fderiv ℝ (fun y => components a (u y) (partialMap u i y)) x
        (EuclideanSpace.single i 1)) +
    leviCivita h (extend a (partialMap u i x)) a (partialMap u i x))

def Small (c : Plane) (r ε : ℝ) : Prop :=
  0 < r ∧ ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u (ball c r) ∧
  (∀ x ∈ ball c r, tension h u x = 0) ∧
  IntegrableOn (density h u) (ball c r) ∧ (∫ x in ball c r, density h u x) < ε

end IndexGeometry.GEO12.HarmonicDisk

namespace Specs.IndexGeometry.GEO12.HarmonicDisk
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.HarmonicDisk
open _root_.IndexGeometry.GEO12.Extrinsic

def estimates : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N),
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    (∀ (u : Plane → N) c r, Small h u c r ε →
      ∀ x ∈ ball c (r / 2), r * Real.sqrt (2 * density h u x) ≤
        C * Real.sqrt (∫ y in ball c r, density h u y)) ∧
    ∀ (n : ℕ) (e : N → Ambient n), ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e →
      Topology.IsClosedEmbedding e →
      (∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x)) →
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧
        ∀ (u : Plane → N) c r, Small h u c r ε →
        ∀ z ∈ ball (0 : Plane) θ,
          ‖iteratedFDeriv ℝ (k + 1) (fun y : Plane => e (u (c + r • y))) z‖ ≤
            A * Real.sqrt (∫ y in ball c r, density h u y)

end Specs.IndexGeometry.GEO12.HarmonicDisk
