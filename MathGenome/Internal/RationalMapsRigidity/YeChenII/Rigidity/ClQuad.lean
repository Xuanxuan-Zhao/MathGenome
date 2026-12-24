import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Coefficient
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClQuad
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section

namespace YeChenII

abbrev quadraticPull : ClQuadSpec.quadraticPull_type :=
  ClQuadSpec.quadraticPull

abbrev quadraticTransitionOn : ClQuadSpec.quadraticTransitionOn_type :=
  ClQuadSpec.quadraticTransitionOn

abbrev quadraticOrderAt : ClQuadSpec.quadraticOrderAt_type :=
  ClQuadSpec.quadraticOrderAt

abbrev quadraticMeasure : ClQuadSpec.quadraticMeasure_type :=
  ClQuadSpec.quadraticMeasure

abbrev quadraticContract : ClQuadSpec.quadraticContract_type :=
  ClQuadSpec.quadraticContract

abbrev quadraticPhase : ClQuadSpec.quadraticPhase_type :=
  ClQuadSpec.quadraticPhase

abbrev quadraticPush : ClQuadSpec.quadraticPush_type :=
  ClQuadSpec.quadraticPush

abbrev SphereDifferential : ClQuadSpec.SphereDifferential_type :=
  ClQuadSpec.SphereDifferential_value

abbrev SphereQuadraticDifferential : ClQuadSpec.SphereQuadraticDifferential_type :=
  ClQuadSpec.SphereQuadraticDifferential

abbrev SphereOneForm : ClQuadSpec.SphereOneForm_type :=
  ClQuadSpec.SphereOneForm

abbrev sphereDifferentialOfCharts : ClQuadSpec.sphereDifferentialOfCharts_type :=
  ClQuadSpec.sphereDifferentialOfCharts

abbrev sphereDifferentialRestrict : ClQuadSpec.sphereDifferentialRestrict_type :=
  ClQuadSpec.sphereDifferentialRestrict

abbrev sphereDifferentialDomain : ClQuadSpec.sphereDifferentialDomain_type :=
  ClQuadSpec.sphereDifferentialDomain

abbrev sphereDifferentialIn : ClQuadSpec.sphereDifferentialIn_type :=
  ClQuadSpec.sphereDifferentialIn

abbrev sphereQuadraticMeromorphic : ClQuadSpec.sphereQuadraticMeromorphic_type :=
  ClQuadSpec.sphereQuadraticMeromorphic

abbrev sphereQuadraticHolomorphic : ClQuadSpec.sphereQuadraticHolomorphic_type :=
  ClQuadSpec.sphereQuadraticHolomorphic

abbrev sphereQuadraticGermEq : ClQuadSpec.sphereQuadraticGermEq_type :=
  ClQuadSpec.sphereQuadraticGermEq

abbrev sphereDifferentialChart : ClQuadSpec.sphereDifferentialChart_type :=
  ClQuadSpec.sphereDifferentialChart

abbrev sphereQuadraticOrderAt : ClQuadSpec.sphereQuadraticOrderAt_type :=
  ClQuadSpec.sphereQuadraticOrderAt

abbrev sphereQuadraticMeasure : ClQuadSpec.sphereQuadraticMeasure_type :=
  ClQuadSpec.sphereQuadraticMeasure

abbrev sphereQuadraticContract : ClQuadSpec.sphereQuadraticContract_type :=
  ClQuadSpec.sphereQuadraticContract

abbrev sphereQuadraticPhase : ClQuadSpec.sphereQuadraticPhase_type :=
  ClQuadSpec.sphereQuadraticPhase

abbrev planeSphereQuadraticPull : ClQuadSpec.planeSphereQuadraticPull_type :=
  ClQuadSpec.planeSphereQuadraticPull

abbrev sphereQuadraticPull : ClQuadSpec.sphereQuadraticPull_type :=
  ClQuadSpec.sphereQuadraticPull

abbrev sphereQuadraticPush : ClQuadSpec.sphereQuadraticPush_type :=
  ClQuadSpec.sphereQuadraticPush

/-- The quadratic coefficient law for the overlap of the two standard sphere charts. -/
theorem sphereQuadratic_reciprocal : ClQuadSpec.sphereQuadratic_reciprocal_type := by
  classical
  intro U q z hz
  have hparam :
      (D12Complex.sphereCoordinate .reciprocal).symm z =
        (D12Complex.sphereCoordinate .finite).symm z⁻¹ :=
    D12Complex.infinityParametrization_ne_zero z hz
  unfold ClQuadSpec.sphereDifferentialIn ClQuadSpec.quadraticPull
  rw [(hasDerivAt_inv hz).deriv]
  simp [hparam, hz]

end YeChenII
