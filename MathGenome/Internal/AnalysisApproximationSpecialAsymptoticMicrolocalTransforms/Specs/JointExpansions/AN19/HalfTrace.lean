import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory Filter
namespace JointExpansions.AN19.Flat
variable {n : ℕ}

/-- The absolutely continuous slice representative has value z at zero. -/
def sliceEndpoint (f g : ℝ → ℂ) (z : ℂ) : Prop :=
  f =ᵐ[halfLine] fun t => z + ∫ s in (0:ℝ)..t, g s

/-- Squared Fourier-multiplier norm before division by (2π)^n.
Orders 3/2 and 1/2 correspond to m = 3 and m = 1. -/
def boundaryDensity (m : ℕ) (a : ySpace n) (η : E n) : ℝ :=
  kappa η ^ m * ‖a η‖ ^ 2

def traceBound (m : ℕ) (a : ySpace n) (r : ℝ) : Prop :=
  Integrable (boundaryDensity m a) ∧
  (∫ η, boundaryDensity m a η) ≤ 2 * ((2 * Real.pi)^n * r)

def Expected.halfTrace : Prop :=
  ∀ n : ℕ, ∃ (T : ySpace n ≃L[ℂ] ySpace n) (d b : H2 n → ySpace n),
    isYTransform T ∧ (∀ a, ‖T a‖ ^ 2 = (2 * Real.pi)^n * ‖a‖ ^ 2) ∧
    ∀ u : H2 n,
      (∃ F G H, firstSlices T u.val.1 F G ∧
        hasYTransform T (u.val.2 (Fin.last n) (Fin.last n)) H ∧
        ∀ᵐ η, weakTime (G η) (H η) ∧
          sliceEndpoint (F η) (G η) (T (d u) η) ∧
          sliceEndpoint (G η) (H η) (-(T (b u) η))) ∧
      (∀ f, compactSmoothUpTo f → representsH2 u f →
        (⇑(d u) =ᵐ[volume] fun y => f (point y 0)) ∧ ⇑(b u) =ᵐ[volume] outward f) ∧
      traceBound 3 (T (d u)) (h2Norm u ^ 2) ∧
      traceBound 1 (T (b u)) (h2Norm u ^ 2) ∧
      ∀ v : H2 n, traceBound 3 (T (d u - d v)) (graphDistSq2 u v) ∧
        traceBound 1 (T (b u - b v)) (graphDistSq2 u v)

end JointExpansions.AN19.Flat
