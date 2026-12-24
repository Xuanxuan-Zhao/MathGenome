import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClInfconj
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClVelocityweak

open Set Metric D12Complex MeasureTheory

noncomputable section

namespace YeChenII.EnMotionSpec

open DiskSpec (S sphericalArea)
open RatdefsSpec (ratIterate)
open DynSpec (fatouSet)
open ClBallSpec (ParameterBall)
open ClRecorddefsSpec (BasinRecords BasinPhase ConstantBasinDataDisk)
open ClInfconjSpec (basinDiskParameter HolomorphicVectorFieldOn)
open ClSectionSpec
open ClVelocitySpec (DiskMotion motionVelocity)
open DegreeDefsSpec (degreeCoordinate)
open CoefficientSpec (SphereCoefficient)
open QcSpec (HasSphereVectorDbar)

/-- Proposition 18.10, including the Fatou exhaustion and the phase and
critical-orbit identities on the constant-basin-data disk. -/
def constantBasinDataMotion_type : Prop :=
  ∀ {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base),
    let C := R.toBasinCoordinates
    let f := C.rat base
    let X₀ := C.trappingSet base
    let b := basinDiskParameter D
    let F := fun t => C.rat (b t)
    let c := fun (i : Fin (2 * d - 2)) t => B.criticalPoint i (b t).val
    fatouSet f = ⋃ n : ℕ, ratIterate f n ⁻¹' X₀ ∧
    ∃ (r : ℝ), r < D.radius ∧ ∃ h : ℂ → S → S,
      DiskMotion r h ∧
      (∀ t ∈ ball 0 r,
        (∃ H : S ≃ₜ S, ∀ p, H p = h t p) ∧
        (∀ p : S, h t (f.val p) = (F t).val (h t p)) ∧
        (∀ (j : BasinPhase B) p,
          p ∈ (C.phaseChart j).disk base.val (C.phaseRadius j.1) →
          h t p = ((C.phaseChart j).chart.symm
            ((b t).val, ((C.phaseChart j).chart (base.val, p)).2)).2) ∧
        (∀ i, h t (c i 0) = c i t) ∧
        (∀ (i : Fin (2 * d - 2)) (m n : ℕ) (p : S),
          ratIterate f n p = ratIterate f m (c i 0) →
          ratIterate (F t) n (h t p) = ratIterate (F t) m (c i t))) ∧
      let X := motionVelocity h
      let δf := familyDerivative (fun t => (F t).val) 0
      (∀ a : SphereCoordinate, Continuous (sectionIn id a a X)) ∧
      infinitesimalConjugacy f.val X = δf ∧
      (∀ i, X (c i 0) =
        deriv (fun t => sphereCoordinate (degreeCoordinate (c i 0)) (c i t)) 0 ∧
        X (f.val (c i 0)) = δf (c i 0)) ∧
      HolomorphicVectorFieldOn (fatouSet f) X ∧
      ∃ ν : SphereCoefficient univ,
        HasSphereVectorDbar univ (sectionVectorField X) ν ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ p ∂sphericalArea, ‖ν p‖ ≤ M

end YeChenII.EnMotionSpec
