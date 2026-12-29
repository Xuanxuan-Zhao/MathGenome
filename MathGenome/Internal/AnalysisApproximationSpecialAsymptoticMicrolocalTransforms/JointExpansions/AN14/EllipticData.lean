import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EllipticData

/-! Real Legendre integrals with parameter m = k², for 0 < m < 1 and n < 1.
The amplitude φ may have either sign. -/

noncomputable section
namespace JointExpansions.AN14.Legendre

/-- Legendre's weight w at angle θ. -/
def weight (m θ : ℝ) : ℝ := Specs.JointExpansions.AN14.Legendre.weight m θ

/-- Incomplete integral of the first kind. -/
def F (φ m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, 1 / weight m θ

/-- Incomplete integral of the second kind. -/
def E (φ m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, weight m θ

/-- Incomplete integral of the third kind with characteristic n. -/
def Pi (n φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, 1 / ((1 - n * Real.sin θ ^ 2) * weight m θ)

/-- Complete integral of the first kind. -/
def K (m : ℝ) : ℝ := F (Real.pi / 2) m

/-- Complete integral of the second kind. -/
def completeE (m : ℝ) : ℝ := E (Real.pi / 2) m

/-- Complete integral of the third kind. -/
def completePi (n m : ℝ) : ℝ := Pi n (Real.pi / 2) m

end JointExpansions.AN14.Legendre
