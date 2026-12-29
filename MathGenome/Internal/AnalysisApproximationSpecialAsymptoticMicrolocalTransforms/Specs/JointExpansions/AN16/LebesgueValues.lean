import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierData
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace JointExpansions.AN16

/-- Centered mean oscillation about a specified value. Local integrability
ensures that the Bochner integrals are defined at all small positive radii. -/
def HasLebesgueValue (g : ℝ → ℂ) (u : ℝ) (ℓ : ℂ) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ IntegrableOn g (Icc (u - δ) (u + δ))) ∧
  Tendsto (fun r : ℝ =>
    (∫ x in Icc (u - r) (u + r), ‖g x - ℓ‖) / (2 * r))
    (𝓝[>] 0) (𝓝 0)

/-- For u positive, all sufficiently small centered intervals lie in (0,∞).
Values of the representative outside the positive line are immaterial. -/
def HasPositiveLebesgueValue (g : ℝ → ℂ) (u : ℝ) (ℓ : ℂ) : Prop :=
  0 < u ∧ HasLebesgueValue g u ℓ

/-- AN-16 real-line convention (the scalar coordinate form of AN-19). -/
def lineFourier (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * ↑(x * ξ)) * g x

/-- Abel inverse on integrable representatives. The formula is total in
the real parameter for taking limits from ε > 0. -/
def abelInverse (g : ℝ → ℂ) (_hg : Integrable g) (ε u : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ ξ : ℝ, Complex.exp (Complex.I * ↑(u * ξ)) *
      (Real.exp (-ε * |ξ|) : ℂ) * lineFourier g ξ

/-- Gaussian inverse on integrable representatives, used for ε > 0. -/
def gaussianInverse (g : ℝ → ℂ) (_hg : Integrable g) (ε u : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ ξ : ℝ, Complex.exp (Complex.I * ↑(u * ξ)) *
      (Real.exp (-ε * ξ ^ 2) : ℂ) * lineFourier g ξ

namespace Expected
def lebesgueValueType := (ℝ → ℂ) → ℝ → ℂ → Prop
def lineFourierType := (ℝ → ℂ) → ℝ → ℂ
def dampedInverseType := (g : ℝ → ℂ) → Integrable g → ℝ → ℝ → ℂ
end Expected
end JointExpansions.AN16
