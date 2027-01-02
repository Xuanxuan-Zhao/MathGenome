import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Oscillation

noncomputable section
open MeasureTheory Set
namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.WeakCylinders

def upToTop {n : ℕ} (r : ℝ) (c : Point n) : Set (Point n) :=
  Ioc (c.1 - r^2) c.1 ×ˢ Metric.ball c.2 r

def parabolicDist {n : ℕ} (x y : Point n) : ℝ :=
  max (Real.sqrt (dist x.1 y.1)) (dist x.2 y.2)

def backwardHolder : Prop :=
  ∀ (n : ℕ) (l L D : ℝ), 0 < l → l ≤ L → 0 ≤ D →
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ} {c : Point n} {d F : ℝ} {A : Diffusion n} {B : Field n} {f w : Scalar n},
      0 < R → R * d ≤ D → WeakSolution (Q R c) l L d F A B f w →
      (∀ r : ℝ, 0 < r → r ≤ R → oscillation (Q r c) w ≤
        C * (r/R)^α * (oscillation (Q R c) w + R^2*F)) ∧
      ∃ v : Scalar n, v =ᵐ[measureOn (Q R c)] w ∧
        ∀ r : ℝ, 0 < r → r < R → ContinuousOn v (upToTop r c) ∧
          ∀ x ∈ upToTop r c, ∀ y ∈ upToTop r c,
            |v x - v y| ≤ C * (parabolicDist x y / (R-r))^α *
              (oscillation (Q R c) w + R^2*F)

end Specs.IndexGeometry.GEO12
