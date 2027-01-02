import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TruncationEnergy

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace IndexGeometry.GEO12.SmallNorm
open WeakCylinders

def dimension (n : ℕ) : ℝ := max (n : ℝ) 3
def exponent (n : ℕ) : ℝ := 2 * (1 + 2 / dimension n)
def gain (n : ℕ) : ℝ := 2 / (dimension n + 2)
def radius (j : ℕ) : ℝ := 1/2 + (1/2 : ℝ)^(j+1)
def level (j : ℕ) : ℝ := (1 - (1/2 : ℝ)^j) / 2

variable {n : ℕ}
def mass (r : ℝ) (c : Point n) (u : Scalar n) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((u z)^2) ∂measureOn (Q r c)

def excess (c : Point n) (u : Scalar n) (j : ℕ) : ℝ≥0∞ :=
  mass (radius j) c (truncate (level j) u)

end IndexGeometry.GEO12.SmallNorm

namespace Specs.IndexGeometry.GEO12.SmallNorm
open _root_.IndexGeometry.GEO12.WeakCylinders _root_.IndexGeometry.GEO12.SmallNorm

def parabolic : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (c : Point n) (u : Scalar n) (g : Field n),
    0 < R → LocalEnergy (Q R c) u g →
    (∃ K ⊆ Metric.ball c.2 R, IsCompact K ∧
      ∀ᵐ z ∂measureOn (Q R c), z.2 ∉ K → u z = 0) →
    eLpNorm u (ENNReal.ofReal (exponent n)) (measureOn (Q R c)) ^ 2 ≤
      ENNReal.ofReal C * (sliceSup R c u + eLpNorm g 2 (measureOn (Q R c)) ^ 2 + mass R c u)

def iteration : Prop :=
  ∀ (n : ℕ) (l L D : ℝ), 0 < l → l ≤ L → 0 ≤ D →
    ∃ C b : ℝ, 0 < C ∧ 1 < b ∧
      ∀ {c : Point n} {A : Diffusion n} {B : Field n} {u : Scalar n},
      Subsolution (Q 1 c) l L D A B u → (∀ᵐ z ∂measureOn (Q 1 c), 0 ≤ u z) →
      ∀ j : ℕ, excess c u (j+1) ≤ ENNReal.ofReal (C * b^j) * excess c u j ^ (1 + gain n)

def smallNorm : Prop :=
  ∀ (n : ℕ) (l L D : ℝ), 0 < l → l ≤ L → 0 ≤ D →
    ∃ η : ℝ, 0 < η ∧
      ∀ {c : Point n} {A : Diffusion n} {B : Field n} {u : Scalar n},
      Subsolution (Q 1 c) l L D A B u → (∀ᵐ z ∂measureOn (Q 1 c), 0 ≤ u z) →
      mass 1 c u ≤ ENNReal.ofReal η →
      ∀ᵐ z ∂measureOn (Q (1/2) c), u z ≤ 1/2

def scaled : Prop :=
  ∀ (n : ℕ) (l L D : ℝ), 0 < l → l ≤ L → 0 ≤ D →
    ∃ C : ℝ, 0 < C ∧
      ∀ {c : Point n} {A : Diffusion n} {B : Field n} {u : Scalar n} {r R d : ℝ},
      0 < r → r < R → R * d ≤ D →
      Subsolution (Q R c) l L d A B u → (∀ᵐ z ∂measureOn (Q R c), 0 ≤ u z) →
      ∀ᵐ z ∂measureOn (Q r c), ENNReal.ofReal (u z) ≤
        ENNReal.ofReal (C * (R-r) ^ (-((n : ℝ)+2)/2)) * eLpNorm u 2 (measureOn (Q R c))

end Specs.IndexGeometry.GEO12.SmallNorm
