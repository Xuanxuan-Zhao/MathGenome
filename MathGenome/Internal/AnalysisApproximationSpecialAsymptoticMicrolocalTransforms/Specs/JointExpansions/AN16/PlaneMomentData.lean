import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MomentConditions
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.GrassmannData

/-! AN16-D02-05, paper.tex 17932–17947. The moment condition also
applies to data without compact support when all the moments converge. -/
noncomputable section
open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16

/-- Domain of the global moment condition. Integrability is absolute
and is required separately on each normal fiber. -/
def planeMomentDomain {d n : ℕ} (g : (V : Plane d n) → planeOffset V → ℂ) : Prop :=
  1 ≤ d ∧ d < n ∧ smoothPlaneData g ∧
    ∀ (j : ℕ) (V : Plane d n) (u : planeOffset V),
      Integrable (fun y : planeOffset V => (dot y.val u.val : ℂ) ^ j * g V y)
        (subspaceVolume (planeOffset V))

def Expected.planeMomentDomainType :=
  {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → Prop

/-- On the indicated domain, each order has one ambient polynomial
whose restrictions give all the directional moments. -/
def planeMomentCondition {d n : ℕ} (g : (V : Plane d n) → planeOffset V → ℂ) : Prop :=
  planeMomentDomain g ∧
    ∀ j : ℕ, ∃ P : E n → ℂ, isHomogeneousPolynomial j P ∧
      ∀ (V : Plane d n) (u : planeOffset V),
        (∫ y : planeOffset V, (dot y.val u.val : ℂ) ^ j * g V y
          ∂subspaceVolume (planeOffset V)) = P u.val

def Expected.planeMomentConditionType :=
  {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → Prop

end JointExpansions.AN16
