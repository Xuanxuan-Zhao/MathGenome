import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.LumerPhillips

open ExpandedFA.Unbounded ExpandedFA.Semigroups
open ExpandedFA.Semigroups.LumerPhillipsSpec

namespace FourVolumeAnalysis.AN09.LumerPhillipsSpec

def generation : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (A : Operator 𝕜 X X), Dense (A.domain : Set X) →
    ((∃ T : C0Semigroup 𝕜 X, C0SemigroupSpec.generatorValue T = A ∧
      ∀ t, ‖T.operators t‖ ≤ 1) ↔
      Dissipative A ∧ ∃ r : ℝ, 0 < r ∧ FullRange A r)

def consequences : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (A : Operator 𝕜 X X),
    Dissipative A → (∃ r : ℝ, 0 < r ∧ FullRange A r) →
    A.IsClosed ∧ ∀ r : ℝ, 0 < r →
      FullRange A r ∧
      algebraMap ℝ 𝕜 r ∈ OperatorDomainsSpec.resolventSetValue A ∧
      ‖OperatorDomainsSpec.resolventValue (algebraMap ℝ 𝕜 r) A‖ ≤ 1 / r

/-- The paper's first-linear ⟨Ax,x⟩ is Lean's second-linear inner x (Ax). -/
def hilbert : Prop :=
  ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (A : Operator 𝕜 H H),
    Dissipative A ↔ ∀ x : A.domain, RCLike.re (inner 𝕜 (x : H) (A x)) ≤ 0

end FourVolumeAnalysis.AN09.LumerPhillipsSpec
