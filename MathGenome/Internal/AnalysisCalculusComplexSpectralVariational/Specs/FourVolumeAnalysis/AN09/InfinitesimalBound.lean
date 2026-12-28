import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.CompactIdeal

open ExpandedFA.Unbounded
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09
open GraphSpec

/-- B is represented on the graph with the printed graph norm.
The arguments in the paper's inner products are reversed in Lean. -/
def Specs.infinitesimalBound : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    ∀ B : graphL2 A →L[ℂ] H, IsCompactOperator B →
    (∀ x z : A.domain, ⟪(z : H), B (graphPoint A x)⟫_ℂ =
      ⟪B (graphPoint A z), (x : H)⟫_ℂ) →
    ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 ≤ b ∧ ∀ x : A.domain,
      ‖B (graphPoint A x)‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖

end FourVolumeAnalysis.AN09
