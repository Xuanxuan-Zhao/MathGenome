import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZConventions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped Matrix ComplexOrder
open MeasureTheory

namespace LocalUniformity.Eisenstein.Hyperbolic

noncomputable section

/-- The ambient coordinates are real part, imaginary part, and height, in order.
All geometric assertions are restricted to the open positive-height set. -/
abbrev Coordinates := Fin 3 → ℝ
abbrev ComplexMatrix := Matrix (Fin 2) (Fin 2) ℂ

def upper : Set Coordinates := {p | 0 < p 2}

def horizontal (p : Coordinates) : ℂ := ⟨p 0, p 1⟩

def model (p : Coordinates) : ComplexMatrix :=
  ((p 2 : ℂ)⁻¹) •
    !![((normSquared (horizontal p) + p 2 ^ 2 : ℝ) : ℂ), horizontal p;
      star (horizontal p), 1]

def fromMatrix (M : ComplexMatrix) : Coordinates :=
  ![(M 0 1).re / (M 1 1).re, (M 0 1).im / (M 1 1).re, ((M 1 1).re)⁻¹]

def action (g : ComplexMatrix) (p : Coordinates) : Coordinates :=
  fromMatrix (g * model p * gᴴ)

def rowHeight (C D : ℂ) (p : Coordinates) : ℝ :=
  p 2 / (normSquared (C * horizontal p + D) + normSquared C * p 2 ^ 2)

def metric (p u v : Coordinates) : ℝ := (∑ i, u i * v i) / p 2 ^ 2

def hyperbolicVolume : Measure Coordinates :=
  (volume.restrict upper).withDensity fun p => ENNReal.ofReal (1 / p 2 ^ 3)

def partialDerivative (i : Fin 3) (f : Coordinates → ℂ) (p : Coordinates) : ℂ :=
  fderiv ℝ f p (Pi.single i 1)

def laplacian (f : Coordinates → ℂ) (p : Coordinates) : ℂ :=
  -(p 2 : ℂ)^2 * (∑ i, partialDerivative i (partialDerivative i f) p) + (p 2 : ℂ) * partialDerivative 2 f p

def energy (f h : Coordinates → ℂ) (p : Coordinates) : ℂ :=
  (p 2 : ℂ)^2 * ∑ i, partialDerivative i f p * star (partialDerivative i h p)

namespace Spec

def modelType := Coordinates → ComplexMatrix
def actionType := ComplexMatrix → Coordinates → Coordinates
def rowHeightType := ℂ → ℂ → Coordinates → ℝ
def metricType := Coordinates → Coordinates → Coordinates → ℝ
def volumeType := Measure Coordinates
def laplacianType := (Coordinates → ℂ) → Coordinates → ℂ

def modelEquivalence : Prop :=
  (∀ p ∈ upper, (model p).PosDef ∧ (model p).det = 1 ∧ fromMatrix (model p) = p) ∧
  ∀ M : ComplexMatrix, M.PosDef → M.det = 1 →
    fromMatrix M ∈ upper ∧ model (fromMatrix M) = M

def actionFormula : Prop :=
  ∀ (g : ComplexMatrix) (p : Coordinates), g.det = 1 → p ∈ upper →
    action g p ∈ upper ∧ model (action g p) = g * model p * gᴴ

def actionLaws : Prop :=
  (∀ p ∈ upper, action 1 p = p) ∧
  ∀ (g h : ComplexMatrix) (p : Coordinates), g.det = 1 → h.det = 1 → p ∈ upper →
    action (g * h) p = action g (action h p)

def heightFormula : Prop :=
  ∀ (g : ComplexMatrix) (p : Coordinates), g.det = 1 → p ∈ upper →
    action g p 2 = rowHeight (g 1 0) (g 1 1) p

def metricInvariance : Prop :=
  ∀ (g : ComplexMatrix) (p : Coordinates), g.det = 1 → p ∈ upper →
    ContDiffAt ℝ ⊤ (action g) p ∧
      ∀ u v : Coordinates,
        metric (action g p) (fderiv ℝ (action g) p u) (fderiv ℝ (action g) p v) =
          metric p u v

def volumeFromMetric : Prop :=
  hyperbolicVolume = (volume.restrict upper).withDensity fun p =>
    ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin 3 =>
      metric p (Pi.single i 1) (Pi.single j 1))))

def volumeInvariance : Prop :=
  ∀ (g : ComplexMatrix), g.det = 1 →
    Measure.map (action g) hyperbolicVolume = hyperbolicVolume

def greenIdentity : Prop :=
  ∀ (f h : Coordinates → ℂ), ContDiffOn ℝ 2 f upper → ContDiffOn ℝ 1 h upper →
    HasCompactSupport h → tsupport h ⊆ upper →
    (∫ p, laplacian f p * star (h p) ∂hyperbolicVolume) =
      ∫ p, energy f h p ∂hyperbolicVolume

def laplacianInvariance : Prop :=
  ∀ (g : ComplexMatrix) (f : Coordinates → ℂ) (p : Coordinates),
    g.det = 1 → p ∈ upper → ContDiffOn ℝ 2 f upper →
    laplacian (f ∘ action g) p = laplacian f (action g p)

end Spec
end
end LocalUniformity.Eisenstein.Hyperbolic
