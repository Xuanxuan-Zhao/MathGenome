import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace A056

/-- Normalized open-ball mass at positive radius. -/
def densityRatio {n : ℕ} (m : ℕ) (μ : Measure (E n)) (x : E n) (r : ℝ) : ℝ≥0∞ :=
  μ (Metric.ball x r) / (ω m * ENNReal.ofReal r ^ m)

/-- Ordinary density, used only where the right limit exists. -/
def density {n : ℕ} (m : ℕ) (μ : Measure (E n)) (x : E n) : ℝ≥0∞ :=
  limUnder (𝓝[>] (0 : ℝ)) (densityRatio m μ x)

/-- The ordinary density exists and equals θ. -/
def hasDensity {n : ℕ} (m : ℕ) (μ : Measure (E n)) (x : E n) (θ : ℝ≥0∞) : Prop :=
  Tendsto (densityRatio m μ x) (𝓝[>] (0 : ℝ)) (𝓝 θ)

/-- Upper density through positive radii. -/
def upperDensity {n : ℕ} (m : ℕ) (μ : Measure (E n)) (x : E n) : ℝ≥0∞ :=
  limsup (densityRatio m μ x) (𝓝[>] (0 : ℝ))

/-- Normalized outer mass, without a measurability requirement on S. -/
def setDensityRatio {n : ℕ} (m : ℕ) (S : Set (E n)) (x : E n) (r : ℝ) : ℝ≥0∞ :=
  H m (S ∩ Metric.ball x r) / (ω m * ENNReal.ofReal r ^ m)

/-- Ordinary density, used only where the right limit exists. -/
def setDensity {n : ℕ} (m : ℕ) (S : Set (E n)) (x : E n) : ℝ≥0∞ :=
  limUnder (𝓝[>] (0 : ℝ)) (setDensityRatio m S x)

/-- The ordinary density exists and equals θ. -/
def hasSetDensity {n : ℕ} (m : ℕ) (S : Set (E n)) (x : E n) (θ : ℝ≥0∞) : Prop :=
  Tendsto (setDensityRatio m S x) (𝓝[>] (0 : ℝ)) (𝓝 θ)

/-- Upper density through positive radii. -/
def setUpperDensity {n : ℕ} (m : ℕ) (S : Set (E n)) (x : E n) : ℝ≥0∞ :=
  limsup (setDensityRatio m S x) (𝓝[>] (0 : ℝ))

/-- Recenter at x and dilate by the reciprocal of the positive radius. -/
def η {n : ℕ} (x : E n) (r : ℝ) (y : E n) : E n :=
  r⁻¹ • (y - x)

/-- Scaled pushforward for r > 0. -/
def blowUp {n : ℕ} (m : ℕ) (μ : Measure (E n)) (x : E n) (r : ℝ) : Measure (E n) :=
  (ENNReal.ofReal r ^ m)⁻¹ • μ.map (η x r)

/-- Convergence of locally finite measures on continuous compactly supported tests. -/
def tendstoOnCompactTests {n : ℕ} {ι : Type*} (ν : ι → Measure (E n))
    (l : Filter ι) (μ : Measure (E n)) : Prop :=
  ∀ φ : E n → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun i => ∫ y, φ y ∂(ν i)) l (𝓝 (∫ y, φ y ∂μ))

namespace DensityDataSpec

def densityRatioType := ∀ {n : ℕ}, ℕ → Measure (E n) → E n → ℝ → ℝ≥0∞
def densityRatioValue : densityRatioType := @A056.densityRatio

def densityType := ∀ {n : ℕ}, ℕ → Measure (E n) → E n → ℝ≥0∞
def densityValue : densityType := @A056.density

def hasDensityType := ∀ {n : ℕ}, ℕ → Measure (E n) → E n → ℝ≥0∞ → Prop
def hasDensityValue : hasDensityType := @A056.hasDensity

def upperDensityType := ∀ {n : ℕ}, ℕ → Measure (E n) → E n → ℝ≥0∞
def upperDensityValue : upperDensityType := @A056.upperDensity

def setDensityRatioType := ∀ {n : ℕ}, ℕ → Set (E n) → E n → ℝ → ℝ≥0∞
def setDensityRatioValue : setDensityRatioType := @A056.setDensityRatio

def setDensityType := ∀ {n : ℕ}, ℕ → Set (E n) → E n → ℝ≥0∞
def setDensityValue : setDensityType := @A056.setDensity

def hasSetDensityType := ∀ {n : ℕ}, ℕ → Set (E n) → E n → ℝ≥0∞ → Prop
def hasSetDensityValue : hasSetDensityType := @A056.hasSetDensity

def setUpperDensityType := ∀ {n : ℕ}, ℕ → Set (E n) → E n → ℝ≥0∞
def setUpperDensityValue : setUpperDensityType := @A056.setUpperDensity

def ηType := ∀ {n : ℕ}, E n → ℝ → E n → E n
def ηValue : ηType := @A056.η

def blowUpType := ∀ {n : ℕ}, ℕ → Measure (E n) → E n → ℝ → Measure (E n)
def blowUpValue : blowUpType := @A056.blowUp

def tendstoOnCompactTestsType := ∀ {n : ℕ}, ∀ {ι : Type*}, (ι → Measure (E n)) → Filter ι → Measure (E n) → Prop
def tendstoOnCompactTestsValue : tendstoOnCompactTestsType := @A056.tendstoOnCompactTests

end DensityDataSpec
end A056
