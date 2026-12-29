import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace A056.LaplacianKernel

def area (m : ℕ) : ℝ := (volume : Measure (E m)).toSphere.real Set.univ

def Γ (m : ℕ) (x : E m) : ℝ :=
  if m = 1 then ‖x‖ / 2
  else if m = 2 then Real.log ‖x‖ / (2 * Real.pi)
  else ‖x‖ ^ (2 - (m : ℝ)) / ((2 - (m : ℝ)) * area m)

variable {m : ℕ}
def axis (i : Fin m) : E m := WithLp.toLp 2 (Pi.single i 1)

def G (i : Fin m) (x : E m) : ℝ := x i * ‖x‖ ^ (-(m : ℝ)) / area m

def K (j k : Fin m) (x : E m) : ℝ :=
  ((if j = k then 1 else 0) - m * x j * x k / ‖x‖ ^ 2) * ‖x‖ ^ (-(m : ℝ)) / area m

def D (i : Fin m) (f : E m → ℝ) (x : E m) : ℝ := fderiv ℝ f x (axis i)

namespace Spec
def localKernel : Prop := ∀ {m : ℕ}, 1 ≤ m → LocallyIntegrable (Γ m) volume
def localGradient : Prop := ∀ {m : ℕ}, 1 ≤ m → ∀ i : Fin m, LocallyIntegrable (G i) volume
def firstDerivative : Prop := ∀ {m : ℕ}, 1 ≤ m → ∀ (i : Fin m) (x : E m), x ≠ 0 →
  HasLineDerivAt ℝ (Γ m) (G i x) x (axis i)
def hessian : Prop := ∀ {m : ℕ}, 2 ≤ m → ∀ (j k : Fin m) (x : E m), x ≠ 0 →
  HasLineDerivAt ℝ (G j) (K j k x) x (axis k)
def fundamental : Prop := ∀ {m : ℕ}, 1 ≤ m → ∀ φ : E m → ℝ, ContDiff ℝ ∞ φ →
  HasCompactSupport φ → (∫ x, Γ m x * ∑ i : Fin m, D i (D i φ) x) = φ 0
def gradientPairing : Prop := ∀ {m : ℕ}, 2 ≤ m → ∀ (i : Fin m) (φ : E m → ℝ),
  ContDiff ℝ ∞ φ → HasCompactSupport φ →
  (∫ x, Γ m x * D i φ x) = - ∫ x, G i x * φ x
end Spec
end A056.LaplacianKernel
