import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ProjectionFamily
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportData

open JointExpansions.AN19
namespace JointExpansions.AN16.C04_04.Expected
open ProjectionFamily

/-- AN16 §4, convex support from all oriented hyperplane projections.
The offset line is identified with E 1 by line. -/
def radonSupport : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {K : Set (E n)}, IsSupportSet K →
    ∀ (T : Dist n) (h : IsCompact (relativeSupport T))
      (D : Direction n → Dist 1), Data T h D →
      (relativeSupport T ⊆ K ↔
        ∀ ω : Direction n, relativeSupport (D ω) ⊆ line '' supportInterval K ω.val)

end JointExpansions.AN16.C04_04.Expected
