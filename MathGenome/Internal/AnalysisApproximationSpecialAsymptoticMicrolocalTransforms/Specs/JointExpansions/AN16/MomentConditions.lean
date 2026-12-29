import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.UniformData
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! AN16-D02-01, paper.tex 17702–17713. As for the Radon data,
the formulas are dimension-independent and the range theorem uses n ≥ 2. -/
noncomputable section
open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16

/-- Restrict a complex polynomial to real coordinates. Homogeneity uses
weight one for every variable and only tests nonzero coefficients, so
the zero function is allowed in every degree. -/
def isHomogeneousPolynomial {n : ℕ} (j : ℕ) (P : E n → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℂ, p.IsHomogeneous j ∧
    ∀ x : E n, P x = MvPolynomial.eval (fun i => (x i : ℂ)) p

def Expected.isHomogeneousPolynomialType := {n : ℕ} → ℕ → (E n → ℂ) → Prop

/-- The two range conditions for uniformly Schwartz hyperplane data.
Regularity is a separate hypothesis in the range theorem. -/
def hyperplaneRangeConditions {n : ℕ} (g : Direction n → ℝ → ℂ) : Prop :=
  (∀ ω s, g (-ω) (-s) = g ω s) ∧
  ∀ j : ℕ, ∃ P : E n → ℂ, isHomogeneousPolynomial j P ∧
    ∀ ω : Direction n, (∫ s : ℝ, (s : ℂ) ^ j * g ω s ∂offsetVolume) = P ω.val

def Expected.hyperplaneRangeConditionsType := {n : ℕ} → (Direction n → ℝ → ℂ) → Prop

end JointExpansions.AN16
