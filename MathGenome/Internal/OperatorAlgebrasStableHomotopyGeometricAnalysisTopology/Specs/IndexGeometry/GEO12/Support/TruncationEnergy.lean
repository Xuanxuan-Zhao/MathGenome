import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakCylinders

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace IndexGeometry.GEO12.WeakCylinders
variable {n : ℕ}

def affineTime (a b d : ℝ) (w : Scalar n) : Scalar n :=
  fun z => a * w z + b - d * z.1

def truncate (k : ℝ) (w : Scalar n) : Scalar n :=
  fun z => max (w z - k) 0

/-- Spatially interior and initially zero, with no restriction at the top. -/
def Cutoff (R : ℝ) (c : Point n) (χ : Scalar n) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ z ∈ Q R c, χ z ∈ Icc (0 : ℝ) 1) ∧
  ∃ t : ℝ, c.1 - R^2 < t ∧ ∃ K ⊆ Metric.ball c.2 R, IsCompact K ∧
    tsupport χ ∩ Q R c ⊆ Ici t ×ˢ K

def dx (χ : Scalar n) (z : Point n) : Space n →L[ℝ] ℝ :=
  (fderiv ℝ χ z).comp (ContinuousLinearMap.inr ℝ ℝ (Space n))

def cutoffCost (U : Set (Point n)) (D : ℝ) (χ y : Scalar n) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((y z)^2 *
    (|fderiv ℝ χ z (1, 0)| + ‖dx χ z‖^2 + D^2 * (χ z)^2)) ∂measureOn U

def sliceSup (R : ℝ) (c : Point n) (u : Scalar n) : ℝ≥0∞ :=
  essSup (fun t => ∫⁻ x in Metric.ball c.2 R, ENNReal.ofReal ((u (t,x))^2))
    (volume.restrict (Ioo (c.1 - R^2) c.1))

end IndexGeometry.GEO12.WeakCylinders

namespace Specs.IndexGeometry.GEO12.TruncationEnergy
open _root_.IndexGeometry.GEO12.WeakCylinders

def affine : Prop :=
  ∀ {n : ℕ} {R : ℝ} {c : Point n} {l L D F : ℝ} {A : Diffusion n} {B : Field n}
    {f w : Scalar n}, 0 < R → WeakSolution (Q R c) l L D F A B f w →
    ∀ a b d : ℝ, |a| * F ≤ d →
    Subsolution (Q R c) l L D A B (affineTime a b d w)

/-- Applies recursively, including to smooth distributional subsolutions. -/
def positivePart : Prop :=
  ∀ {n : ℕ} {R : ℝ} {c : Point n} {l L D : ℝ} {A : Diffusion n} {B : Field n}
    {v : Scalar n}, 0 < R → Subsolution (Q R c) l L D A B v →
    ∀ k : ℝ, Subsolution (Q R c) l L D A B (truncate k v)

def energy : Prop :=
  ∀ (n : ℕ) (l L : ℝ), 0 < l → l ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ {R : ℝ} {c : Point n} {D : ℝ} {A : Diffusion n} {B : Field n}
      {y : Scalar n}, 0 < R → Subsolution (Q R c) l L D A B y →
      (∀ᵐ z ∂measureOn (Q R c), 0 ≤ y z) →
      ∀ χ, Cutoff R c χ → ∃ g, LocalEnergy (Q R c) (χ * y) g ∧
        sliceSup R c (χ * y) + eLpNorm g 2 (measureOn (Q R c)) ^ 2 ≤
          ENNReal.ofReal C * cutoffCost (Q R c) D χ y

end Specs.IndexGeometry.GEO12.TruncationEnergy
