import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C05BidualIsometry
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C05NormExtension
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C05Restriction

namespace JointAnalysis.AN07.C04_05.Spec

open ExpandedFA.P1
universe u v w

def bidualIsometry : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    let J := C04CanonicalMap.Spec.CanonicalEvaluationValue 𝕜 E
    (∀ (x : E) (f : E →L[𝕜] 𝕜), J x f = f x) ∧ Isometry J

def extension : Prop := C05NormExtension.Spec.NormPreservingExtension.{u,v}

/-- Includes closedness of the annihilator and the action on every coset. -/
def restrictionIsometry : Prop := C05Restriction.Spec.RestrictionQuotientIsometry.{u,v}

def adjointNorm : Prop := C05BidualIsometry.Spec.BanachTransposeNormEquality.{u,v,w}

end JointAnalysis.AN07.C04_05.Spec
