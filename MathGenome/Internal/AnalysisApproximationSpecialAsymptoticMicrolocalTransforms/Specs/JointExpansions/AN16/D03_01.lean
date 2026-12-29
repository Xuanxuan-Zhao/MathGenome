import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ProjectionFamily

open JointExpansions.AN19 JointExpansions.AN16.ProjectionFamily
namespace JointExpansions.AN16.D03_01.Expected

def distribution : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (T : Dist n) (h : IsCompact (relativeSupport T))
    (U : Set (Direction n)), U.Nonempty → IsOpen U →
    ∀ D, Data T h D → (∀ ω ∈ U, D ω = 0) → T = 0

def smooth : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ f : E n → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∀ U : Set (Direction n), U.Nonempty → IsOpen U →
    (∀ ω ∈ U, ∀ s, R f ω s = 0) → f = 0

end JointExpansions.AN16.D03_01.Expected
