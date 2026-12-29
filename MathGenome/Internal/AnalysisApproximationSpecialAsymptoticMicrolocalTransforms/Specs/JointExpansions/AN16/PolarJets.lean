import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OffsetJets
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

open JointExpansions.AN19 Complex
namespace JointExpansions.AN16.PolarJets.Expected

/-- AN16-D02-01. Polar data determine a Schwartz function on positive rays.
The signed-ray assertion additionally uses evenness in the range theorem. -/
def extension : Prop := ∀ {n : ℕ} (b : Direction n → ℝ → ℂ) (P : ℕ → E n → ℂ),
  uniformSchwartzHyperplane b →
  (∀ j, isHomogeneousPolynomial j (P j) ∧ ∀ ω : Direction n,
    iteratedDeriv j (b ω) 0 = (-I)^j * P j ω.val) →
  ∃ F : SchwartzMap (E n) ℂ, ∀ ω : Direction n, ∀ r : ℝ, 0 < r → F (r • ω.val) = b ω r

end JointExpansions.AN16.PolarJets.Expected
