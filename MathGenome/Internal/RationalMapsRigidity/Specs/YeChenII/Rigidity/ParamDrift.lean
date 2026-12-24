import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClBall
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClAnnulusdefs

namespace YeChenII.ParamDriftSpec

open DiskSpec ClBallSpec ClSectionSpec ClAnnulusdefsSpec

/-- Claim 18.8: the drift functional on the full space of parameter tangents
has a nonzero value for every chosen chart and admissible common radius. -/
def annulusRotationFunctional_nonzero_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d) (t : B.ball) {U : Set S} {m : ℕ}
    {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {rotation : ℂ},
    IsRotationAnnulusChart (B.rat t) U m r R φ ψ rotation →
    IsAnnulusContourRadius (B.rat t) m φ r R s →
    ∃ Y : holomorphicSections (B.rat t).val,
      annulusRotationFunctional (B.rat t) m φ r R s Y ≠ 0

end YeChenII.ParamDriftSpec
