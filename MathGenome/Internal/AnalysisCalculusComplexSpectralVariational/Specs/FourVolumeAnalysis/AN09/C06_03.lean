import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.LaplaceResolvent

open MeasureTheory Set ExpandedFA ExpandedFA.Semigroups LaplaceResolventSpec
open Unbounded.OperatorDomainsSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09.LaplaceSpec

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

noncomputable section
local instance : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X

/-- Proposition 4.3. The inverse bundle records domain membership and
both inverse identities. The power index is shifted by one. -/
def conclusion (T : C0Semigroup 𝕜 X) (M ω : ℝ) (ζ : 𝕜) : Prop :=
  let A := C0SemigroupSpec.generatorValue T
  let R := resolventValue ζ A
  ζ ∈ resolventSetValue A ∧
  (∃ B : Unbounded.ResolventInverse A ζ, B.inverse = R) ∧
  ∀ n : ℕ,
    (∀ x : X, IntegrableOn (fun t : ℝ => t ^ n • orbit T ζ x t) (Ioi 0)) ∧
    (∀ x : X, (R ^ (n + 1)) x = moment T ζ n x) ∧
    ‖R ^ (n + 1)‖ ≤ M / (RCLike.re ζ - ω) ^ (n + 1)

def laplaceResolventPowers : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (M ω : ℝ) (ζ : 𝕜),
    (∀ t : ℝ≥0, ‖T.operators t‖ ≤ M * Real.exp (ω * (t : ℝ))) →
    ω < RCLike.re ζ → conclusion T M ω ζ

end
end FourVolumeAnalysis.AN09.LaplaceSpec
