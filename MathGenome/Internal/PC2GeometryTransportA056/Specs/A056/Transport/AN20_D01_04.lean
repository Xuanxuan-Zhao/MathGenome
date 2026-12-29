import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_04

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace A056.OT.Gap
open OTPotential

def source : Set ℝ := Ioo (-1) 1
def target : Set ℝ := Ioo (-2) (-1) ∪ Ioo 1 2
def uniform (s : Set ℝ) : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict s
def T (x : ℝ) := if x < 0 then x - 1 else x + 1
def u (x : ℝ) := x^2 / 2 + |x|
def φ (x : ℝ) : EReal := u x
def cost (z : ℝ × ℝ) : EReal := (‖z.1 - z.2‖ ^ 2 / 2 : ℝ)

def Spec.exampleGap : Prop :=
  (∃ μ ν : ProbabilityMeasure ℝ,
    (μ : Measure ℝ) = uniform source ∧ (ν : Measure ℝ) = uniform target ∧
    IsOptimalMap cost μ ν T ∧
    (∀ S, IsOptimalMap cost μ ν S → S =ᵐ[(μ : Measure ℝ)] T)) ∧
  ProperConvex φ ∧ LowerSemicontinuous φ ∧
  (∀ x : ℝ, x ≠ 0 → HasDerivAt u (T x) x) ∧
  subdifferential φ 0 = Icc (-1) 1 ∧
  (∀ A : Set ℝ, MeasurableSet A → MeasurableSet (subgradientImage φ A) ∧
    volume (subgradientImage φ A) = volume A + 2 * Measure.dirac 0 A) ∧
  volume (subgradientImage φ {0}) = 2 ∧
  (∀ y ∈ Icc (-1 : ℝ) 1, target.indicator (fun _ => (2 : ℝ≥0∞)⁻¹) y = 0) ∧
  uniform target (subgradientImage φ {0}) = 0

end A056.OT.Gap
