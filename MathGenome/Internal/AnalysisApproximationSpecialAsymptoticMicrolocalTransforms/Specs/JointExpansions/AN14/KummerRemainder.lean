import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeriesData
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set
noncomputable section
namespace JointExpansions.AN14

def kummerPolynomial (a b : ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, (-1 : ℂ)^n * rising (1+a-b) n / (n.factorial : ℂ) * (t : ℂ)^n

def kummerError (a b z : ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-(z * t)) * (t : ℂ) ^ (a - 1) *
    (((1+t : ℝ) : ℂ) ^ (b-a-1) - kummerPolynomial a b N t)

def Specs.kummerRemainder : Prop :=
  ∀ K : Set (ℂ × ℂ), IsCompact K → (∀ p ∈ K, 0 < p.1.re) →
  ∀ N : ℕ, 1 ≤ N → ∀ δ : ℝ, 0 < δ → δ < Real.pi / 2 →
  ∃ C : ℝ, 0 < C ∧ ∀ a b : ℂ, (a,b) ∈ K → ∀ z : ℂ,
    1 ≤ ‖z‖ → |z.arg| ≤ Real.pi / 2 - δ →
    IntegrableOn (kummerError a b z N) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), ‖kummerError a b z N t‖) ≤ C * ‖z‖ ^ (-a.re - (N : ℝ))

end JointExpansions.AN14
