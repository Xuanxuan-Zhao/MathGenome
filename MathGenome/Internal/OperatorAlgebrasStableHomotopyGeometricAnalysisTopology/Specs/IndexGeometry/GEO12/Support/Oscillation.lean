import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakCylinders

open MeasureTheory Set
namespace Specs.IndexGeometry.GEO12.Oscillation
open _root_.IndexGeometry.GEO12.WeakCylinders

def improvement : Prop :=
  ∀ (n : ℕ) (l L D : ℝ), 0 < l → l ≤ L → 0 ≤ D →
    ∃ μ ∈ Ioo (0 : ℝ) 1, ∀ {A : Diffusion n} {B : Field n} {v : Scalar n},
      Subsolution (Q (3/2) 0) l L D A B v →
      (∀ᵐ z ∂measureOn (Q (3/2) 0), v z ≤ 1) →
      ENNReal.ofReal ((volume (Ioo (-2 : ℝ) (-1) ×ˢ Metric.ball (0 : Space n) 1)).toReal / 2)
        ≤ measureOn (Ioo (-2) (-1) ×ˢ Metric.ball (0 : Space n) 1) {z | v z ≤ 0} →
      ∀ᵐ z ∂measureOn (Q (1/2) 0), v z ≤ 1 - μ

def contraction : Prop :=
  ∀ (n : ℕ) (l L D : ℝ), 0 < l → l ≤ L → 0 ≤ D →
    ∃ μ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ} {c : Point n} {d F : ℝ} {A : Diffusion n} {B : Field n} {f w : Scalar n},
      0 < R → R * d ≤ D → WeakSolution (Q R c) l L d F A B f w →
      oscillation (Q (R/4) c) w ≤ (1 - μ/4) * oscillation (Q R c) w + C * R^2 * F

end Specs.IndexGeometry.GEO12.Oscillation
