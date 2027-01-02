import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FormEquation
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

noncomputable section
namespace IndexGeometry.AN10.StripIntegral
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex powers of a positive invertible bounded operator via its selfadjoint logarithm. -/
def cpow (A : H →L[ℂ] H) (z : ℂ) := NormedSpace.exp (z • CFC.log A)

def kernel (A X : H →L[ℂ] H) (θ t : ℝ) :=
  (FormEquation.Spec.weight θ t : ℂ) •
    (cpow A (-(Complex.I * t)) * X * cpow A (Complex.I * t))

def solution (A X : H →L[ℂ] H) (θ : ℝ) :=
  Complex.exp (-Complex.I * θ / 2) • ∫ t : ℝ, kernel A X θ t

def lhs (A Y : H →L[ℂ] H) (θ : ℝ) :=
  cpow A (1/2) * Y * cpow A (-(1/2)) +
  Complex.exp (Complex.I * θ) • (cpow A (-(1/2)) * Y * cpow A (1/2))

def Spec.stripIntegral : Prop :=
  ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A X : K →L[ℂ] K) (θ : ℝ), IsStrictlyPositive A → |θ| < Real.pi →
    MeasureTheory.Integrable (kernel A X θ) ∧
    ∀ Y, X = lhs A Y θ ↔ Y = solution A X θ

end IndexGeometry.AN10.StripIntegral
