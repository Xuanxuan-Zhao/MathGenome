import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace A056

def mollifierBump (d : ℕ) (x : E d) : ℝ :=
  if ‖x‖ < 1 then Real.exp (-1 / (1 - ‖x‖ ^ 2)) else 0

def mollifier (d : ℕ) (x : E d) : ℝ :=
  (∫ y, mollifierBump d y ∂euclideanVolume d)⁻¹ * mollifierBump d x

def scaledMollifier (d : ℕ) (t : ℝ) (x : E d) : ℝ :=
  (t ^ d)⁻¹ * mollifier d (t⁻¹ • x)

namespace MollifierKernelSpec

def bumpType := (d : ℕ) → E d → ℝ
def bumpValue : bumpType := fun _ x =>
  if ‖x‖ < 1 then Real.exp (-1 / (1 - ‖x‖ ^ 2)) else 0
def normalizedValue : bumpType := fun d x =>
  (∫ y, bumpValue d y ∂volume)⁻¹ * bumpValue d x
def scaledType := (d : ℕ) → ℝ → E d → ℝ
def scaledValue : scaledType := fun d t x =>
  (t ^ d)⁻¹ * normalizedValue d (t⁻¹ • x)

def properties {d : ℕ} (f : E d → ℝ) (t : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ x, f (-x) = f x) ∧ (∀ x, 0 ≤ f x) ∧
  (∀ x, ‖x‖ < t → 0 < f x) ∧ tsupport f = Metric.closedBall 0 t ∧
  HasCompactSupport f ∧ Integrable f (euclideanVolume d) ∧
  (∫ x, f x ∂euclideanVolume d) = 1

def mollifier_properties : Prop := ∀ d, properties (mollifier d) 1
def scaledMollifier_properties : Prop :=
  ∀ d t, 0 < t → properties (scaledMollifier d t) t
def mollifier_dim_zero : Prop := ∀ x, mollifier 0 x = 1
def scaledMollifier_dim_zero : Prop := ∀ t x, scaledMollifier 0 t x = 1

end MollifierKernelSpec
end A056
